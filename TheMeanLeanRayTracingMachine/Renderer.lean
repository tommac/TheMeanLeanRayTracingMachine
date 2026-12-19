/-
  TheMeanLeanRayTracingMachine.Renderer
  Zero-contention, zero-MProd-boxing, 100% deterministic multi-core parallel renderer
  with per-thread cache-isolated `SceneData` replicas and tail-recursive scanline loops.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material
import TheMeanLeanRayTracingMachine.Geometry
import TheMeanLeanRayTracingMachine.BVH
import TheMeanLeanRayTracingMachine.Integrator
import TheMeanLeanRayTracingMachine.PostProcess

namespace TheMeanLeanRayTracingMachine

open FastArray

structure RenderConfig where
  width        : Nat    := 960
  height       : Nat    := 540
  spp          : Nat    := 48
  maxBounces   : Nat    := 8
  numTasks     : Nat    := 28     -- 1 = single-core; >1 = heterogeneous P+E core balanced workers
  exposure     : Float  := 1.05
  fireflyClamp : Float  := 14.0
  denoise      : Bool   := true
  denoiseMix   : Float  := 0.78
  fastPreview  : Bool   := false  -- true = primary + shadow real-time preview kernel
  frameSeed    : UInt64 := 1
  deriving Repr, Inhabited

structure RenderStats where
  width        : Nat
  height       : Nat
  spp          : Nat
  totalRays    : UInt64
  elapsedSec   : Float
  mraysPerSec  : Float
  deriving Repr, Inhabited

private structure StripeResult where
  color  : FloatArray
  albedo : FloatArray
  normal : FloatArray
  rays   : UInt64

private instance : Inhabited StripeResult :=
  ⟨⟨FloatArray.empty, FloatArray.empty, FloatArray.empty, 0⟩⟩

/-! ## Per-Worker Thread-Local Deep Clone (`m_rc == 1`, zero cross-core cache sharing) -/

private partial def cloneFloatLoop (src : @& FloatArray) (dst : FloatArray) (i n : USize) : FloatArray :=
  if i >= n then dst
  else cloneFloatLoop src (dst.push (fget src i)) (i + 1) n

private def cloneFloatArrayLocal (src : @& FloatArray) : FloatArray :=
  cloneFloatLoop src (FloatArray.emptyWithCapacity src.size) 0 src.usize

private partial def cloneU32Loop (src : @& Array UInt32) (dst : Array UInt32) (i n : USize) : Array UInt32 :=
  if i >= n then dst
  else cloneU32Loop src (dst.push (u32get src i)) (i + 1) n

private def cloneU32ArrayLocal (src : @& Array UInt32) : Array UInt32 :=
  cloneU32Loop src (Array.mkEmpty src.size) 0 src.usize

private def cloneEnvMapLocal (e : @& EnvMapData) : EnvMapData :=
  if !e.isActive then e
  else
    { e with
      pixels      := cloneFloatArrayLocal e.pixels
      marginalCdf := cloneFloatArrayLocal e.marginalCdf
      condCdf     := cloneFloatArrayLocal e.condCdf }

private def cloneSceneThreadLocal (s : @& SceneData) : SceneData :=
  { s with
    matParams      := cloneFloatArrayLocal s.matParams
    matCodes       := cloneU32ArrayLocal s.matCodes
    sphereGeom     := cloneFloatArrayLocal s.sphereGeom
    sphereVel      := cloneFloatArrayLocal s.sphereVel
    sphereMat      := cloneU32ArrayLocal s.sphereMat
    triGeom        := cloneFloatArrayLocal s.triGeom
    triNorm        := cloneFloatArrayLocal s.triNorm
    triMat         := cloneU32ArrayLocal s.triMat
    lightPrimCodes := cloneU32ArrayLocal s.lightPrimCodes
    bvhPrims       := cloneU32ArrayLocal s.bvhPrims
    bvhBounds      := cloneFloatArrayLocal s.bvhBounds
    bvhMeta        := cloneU32ArrayLocal s.bvhMeta
    envMap         := cloneEnvMapLocal s.envMap }

/-- Zero-allocation tail-recursive FloatArray slice append (`dst` stays `m_rc == 1` in-place!). -/
private partial def appendFloatRange (src : @& FloatArray) (dst : FloatArray)
    (idx stop : USize) : FloatArray :=
  if idx >= stop then dst
  else appendFloatRange src (dst.push (fget src idx)) (idx + 1) stop

/-- Zero-allocation tail-recursive fast-preview supersampling accumulator. -/
private partial def accumFastSamples
    (scene : @& SceneData) (cam : @& Camera)
    (fx fy invW invH : Float) (sIdx spp : UInt32) (shadowHint : UInt32)
    (rAcc gAcc bAcc : Float) (rays : UInt64) : FastSample :=
  if sIdx >= spp then
    let invS := 1.0 / (if spp == 0 then 1.0 else spp.toFloat)
    ⟨rAcc * invS, gAcc * invS, bAcc * invS, rays, shadowHint⟩
  else
    let (jx, jy) := if spp == 1 then (0.5, 0.5) else r2Subpixel sIdx 0.25 0.75
    let u := (fx + jx) * invW
    let v := 1.0 - (fy + jy) * invH
    let cr := Camera.generateRay cam u v 0 false
    let fs := traceFastPreviewRay scene cr.ox cr.oy cr.oz cr.dx cr.dy cr.dz 0.5 shadowHint
    accumFastSamples scene cam fx fy invW invH (sIdx + 1) spp fs.shadowHint
      (rAcc + fs.r) (gAcc + fs.g) (bAcc + fs.b) (rays + fs.rays)

/-- Unboxed tail-recursive per-pixel Monte Carlo sample accumulator (threads `shadowHint` across samples!). -/
private partial def accumPixelSamples
    (scene : @& SceneData) (cam : @& Camera)
    (px py : UInt64) (fx fy invW invH : Float)
    (cpX cpY : Float)
    (sIdx spp : UInt32) (maxBounces : UInt32) (fireflyClamp : Float) (frameSeed : UInt64)
    (shadowHint : UInt32)
    (accR accG accB albR albG albB nrmX nrmY nrmZ : Float)
    (rays : UInt64) : TraceSample :=
  if sIdx >= spp then
    let invS := 1.0 / (if spp == 0 then 1.0 else spp.toFloat)
    let avgN := Vec3.normalize ⟨nrmX * invS, nrmY * invS, nrmZ * invS⟩
    ⟨accR * invS, accG * invS, accB * invS,
     albR * invS, albG * invS, albB * invS,
     avgN.x, avgN.y, avgN.z, rays, 0, shadowHint⟩
  else
    let (jx, jy) := if spp == 1 then (0.5, 0.5) else r2Subpixel sIdx cpX cpY
    let u := (fx + jx) * invW
    let v := 1.0 - (fy + jy) * invH
    let rng0 := seedPixel px py sIdx.toUInt64 frameSeed
    let cr := Camera.generateRay cam u v rng0 scene.hasMotionBlur
    let smp := traceCameraRay scene cr.ox cr.oy cr.oz cr.dx cr.dy cr.dz cr.time maxBounces fireflyClamp cr.rng shadowHint
    accumPixelSamples scene cam px py fx fy invW invH cpX cpY
      (sIdx + 1) spp maxBounces fireflyClamp frameSeed smp.shadowHint
      (accR + smp.radR) (accG + smp.radG) (accB + smp.radB)
      (albR + smp.albR) (albG + smp.albG) (albB + smp.albB)
      (nrmX + smp.nrmX) (nrmY + smp.nrmY) (nrmZ + smp.nrmZ)
      (rays + smp.raysUsed)

/-! ## Zero-MProd Tail-Recursive Pixel & Row Scanline Loops (Threading `shadowHint` Across Pixels!) -/

private partial def renderFastRowLoop
    (scene : @& SceneData) (cam : @& Camera)
    (x w : UInt32) (fy invW invH : Float) (spp shadowHint : UInt32)
    (colBuf : FloatArray) (albBuf nrmBuf : FloatArray) (rays : UInt64) : StripeResult :=
  if x >= w then
    ⟨colBuf, albBuf, nrmBuf, rays⟩
  else
    let fs := accumFastSamples scene cam x.toFloat fy invW invH 0 spp shadowHint 0.0 0.0 0.0 0
    let colBuf := ((colBuf.push fs.r).push fs.g).push fs.b
    renderFastRowLoop scene cam (x + 1) w fy invW invH spp fs.shadowHint colBuf albBuf nrmBuf (rays + fs.rays)

private partial def renderPathRowLoop
    (scene : @& SceneData) (cam : @& Camera)
    (x w : UInt32) (py : UInt64) (fy invW invH : Float)
    (spp maxB : UInt32) (fireflyClamp : Float) (frameSeed : UInt64) (needGBuf : Bool)
    (shadowHint : UInt32)
    (colBuf albBuf nrmBuf : FloatArray) (rays : UInt64) : StripeResult :=
  if x >= w then
    ⟨colBuf, albBuf, nrmBuf, rays⟩
  else
    let px := x.toUInt64
    let fx := x.toFloat
    let cpSeed := seedPixel px py 0xABCDEF frameSeed
    let (cpX, cpSeed2) := rngFloat cpSeed
    let (cpY, _)       := rngFloat cpSeed2
    let pix := accumPixelSamples scene cam px py fx fy invW invH cpX cpY
      0 spp maxB fireflyClamp frameSeed shadowHint
      0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0.0 0
    let colBuf := ((colBuf.push pix.radR).push pix.radG).push pix.radB
    let albBuf := if needGBuf then ((albBuf.push pix.albR).push pix.albG).push pix.albB else albBuf
    let nrmBuf := if needGBuf then ((nrmBuf.push pix.nrmX).push pix.nrmY).push pix.nrmZ else nrmBuf
    renderPathRowLoop scene cam (x + 1) w py fy invW invH spp maxB fireflyClamp frameSeed needGBuf
      pix.shadowHint colBuf albBuf nrmBuf (rays + pix.raysUsed)

private partial def renderStripeRowsLoop
    (scene : @& SceneData) (cam : @& Camera)
    (y h stride w : UInt32) (invW invH : Float)
    (spp maxB : UInt32) (fireflyClamp : Float) (frameSeed : UInt64)
    (fastPreview needGBuf : Bool)
    (colBuf albBuf nrmBuf : FloatArray) (rays : UInt64) : StripeResult :=
  if y >= h then
    ⟨colBuf, albBuf, nrmBuf, rays⟩
  else
    let fy := y.toFloat
    let rowRes :=
      if fastPreview then
        renderFastRowLoop scene cam 0 w fy invW invH spp missPrim colBuf albBuf nrmBuf rays
      else
        renderPathRowLoop scene cam 0 w y.toUInt64 fy invW invH spp maxB fireflyClamp frameSeed needGBuf
          missPrim colBuf albBuf nrmBuf rays
    renderStripeRowsLoop scene cam (y + stride) h stride w invW invH
      spp maxB fireflyClamp frameSeed fastPreview needGBuf
      rowRes.color rowRes.albedo rowRes.normal rowRes.rays

/-- Render all scanlines `y = stripeId, stripeId + stride, ...` into contiguous private buffers. -/
private def renderStripe (sharedScene : SceneData) (cam : Camera) (cfg : RenderConfig)
    (stripeId stride : Nat) (needGBuf isolateClone : Bool) : StripeResult :=
  let localScene := if isolateClone then cloneSceneThreadLocal sharedScene else sharedScene
  let localCam : Camera :=
    if cfg.fastPreview then { cam with lensRadius := 0.0 } else cam
  let w := cfg.width
  let h := cfg.height
  let numRows := if stripeId >= h then 0 else (h - 1 - stripeId) / stride + 1
  let cap := numRows * w * 3
  let colBuf := FloatArray.emptyWithCapacity cap
  let albBuf := FloatArray.emptyWithCapacity (if needGBuf then cap else 0)
  let nrmBuf := FloatArray.emptyWithCapacity (if needGBuf then cap else 0)
  let invW := 1.0 / (Nat.max 1 w).toFloat
  let invH := 1.0 / (Nat.max 1 h).toFloat
  let maxB : UInt32 := UInt32.ofNat cfg.maxBounces
  let spp : UInt32 := UInt32.ofNat (Nat.max 1 cfg.spp)
  renderStripeRowsLoop localScene localCam
    (UInt32.ofNat stripeId) (UInt32.ofNat h) (UInt32.ofNat stride) (UInt32.ofNat w)
    invW invH spp maxB cfg.fireflyClamp cfg.frameSeed cfg.fastPreview needGBuf
    colBuf albBuf nrmBuf 0

private partial def assembleRowsLoop
    (stripes : @& Array StripeResult)
    (y h stride rowFloats : Nat) (needGBuf : Bool)
    (fullCol fullAlb fullNrm : FloatArray) : FloatArray × FloatArray × FloatArray :=
  if y >= h then
    (fullCol, fullAlb, fullNrm)
  else
    let sid := y % stride
    let localRow := y / stride
    let sr := stripes[sid]!
    let startU := USize.ofNat (localRow * rowFloats)
    let stopU  := USize.ofNat ((localRow + 1) * rowFloats)
    let fullCol := appendFloatRange sr.color fullCol startU stopU
    let fullAlb := if needGBuf then appendFloatRange sr.albedo fullAlb startU stopU else fullAlb
    let fullNrm := if needGBuf then appendFloatRange sr.normal fullNrm startU stopU else fullNrm
    assembleRowsLoop stripes (y + 1) h stride rowFloats needGBuf fullCol fullAlb fullNrm

/-- Execute parallel (or single-core when `cfg.numTasks <= 1`) render and return `(FrameBuffer, RenderStats)`. -/
def renderScene (scene : SceneData) (cfg : RenderConfig) : IO (FrameBuffer × RenderStats) := do
  let w := Nat.max 1 cfg.width
  let h := Nat.max 1 cfg.height
  let aspect := w.toFloat / h.toFloat
  let cam := Camera.fromConfig scene.cameraCfg aspect
  let requested := if cfg.numTasks <= 1 then 1 else Nat.min 32 cfg.numTasks
  let stride := Nat.max 1 (Nat.min h requested)
  let needGBuf := cfg.denoise && !cfg.fastPreview

  let t0 ← IO.monoNanosNow

  let stripeResults : Array StripeResult ←
    if stride == 1 then
      let r0 := renderStripe scene cam cfg 0 1 needGBuf false
      pure #[r0]
    else
      let mut tasks : Array (Task StripeResult) := Array.mkEmpty stride
      for s in [0:stride] do
        let sid := s
        let task := Task.spawn (prio := .dedicated) fun _ =>
          renderStripe scene cam cfg sid stride needGBuf true
        tasks := tasks.push task
      let mut outs : Array StripeResult := Array.mkEmpty stride
      for t in tasks do
        outs := outs.push t.get
      pure outs

  let mut sumRays : UInt64 := 0
  for sr in stripeResults do
    sumRays := sumRays + sr.rays

  let fbRaw : FrameBuffer :=
    if stride == 1 then
      let r0 := stripeResults[0]!
      ⟨w, h, r0.color, r0.albedo, r0.normal, sumRays⟩
    else
      let totalFloats := w * h * 3
      let c0 := FloatArray.emptyWithCapacity totalFloats
      let a0 := FloatArray.emptyWithCapacity (if needGBuf then totalFloats else 0)
      let n0 := FloatArray.emptyWithCapacity (if needGBuf then totalFloats else 0)
      let (fc, fa, fn) := assembleRowsLoop stripeResults 0 h stride (w * 3) needGBuf c0 a0 n0
      ⟨w, h, fc, fa, fn, sumRays⟩

  let t1 ← IO.monoNanosNow
  let elapsedSec := fmax 1.0e-6 ((t1 - t0).toFloat * 1.0e-9)
  let mrays := (sumRays.toFloat * 1.0e-6) / elapsedSec

  let fbFinal :=
    if needGBuf then
      denoiseFrameBuffer fbRaw cfg.denoiseMix
    else
      fbRaw

  let stats : RenderStats := {
    width := w
    height := h
    spp := if cfg.fastPreview then cfg.spp else cfg.spp
    totalRays := sumRays
    elapsedSec := elapsedSec
    mraysPerSec := mrays
  }
  return (fbFinal, stats)

end TheMeanLeanRayTracingMachine
