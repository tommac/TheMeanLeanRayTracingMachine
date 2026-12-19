/-
  TheMeanLeanRayTracingMachine.PostProcess
  HDR framebuffer, G-buffer-guided edge-stopping À-Trous wavelet denoiser,
  ACES Narkowicz filmic tone mapping, and IEC 61966-2-1 sRGB quantization.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math

namespace TheMeanLeanRayTracingMachine

open FastArray

structure FrameBuffer where
  width     : Nat
  height    : Nat
  color     : FloatArray  -- `width * height * 3` linear HDR RGB
  albedo    : FloatArray  -- `width * height * 3` first-hit surface albedo
  normal    : FloatArray  -- `width * height * 3` first-hit shading normal
  totalRays : UInt64

@[always_inline] def readVec3Buf (buf : FloatArray) (pixIdx : Nat) : Vec3 :=
  let base := USize.ofNat (pixIdx * 3)
  ⟨fget buf (base + 0), fget buf (base + 1), fget buf (base + 2)⟩

/-- Single pass of a 5×5 B3-spline edge-stopping À-Trous wavelet filter guided by
    surface normal similarity, albedo similarity, and HDR luminance distance. -/
private def atrousPass (w h step : Nat)
    (srcColor albedo normal : FloatArray) (sigmaColor : Float) : FloatArray := Id.run do
  let numPix := w * h
  let mut dst := FloatArray.emptyWithCapacity (numPix * 3)
  let kernel1D : Array Float := #[0.0625, 0.25, 0.375, 0.25, 0.0625]
  let invSigmaC2 := 1.0 / fmax 1.0e-6 (sigmaColor * sigmaColor)
  let invSigmaA2 := 1.0 / (0.12 * 0.12)
  let wi : Int := Int.ofNat w
  let hi : Int := Int.ofNat h
  let stepI : Int := Int.ofNat step

  for y in [0:h] do
    let yi : Int := Int.ofNat y
    for x in [0:w] do
      let xi : Int := Int.ofNat x
      let centerIdx := y * w + x
      let c0 := readVec3Buf srcColor centerIdx
      let a0 := readVec3Buf albedo centerIdx
      let n0 := readVec3Buf normal centerIdx
      let lum0 := Vec3.luminance c0

      let mut sumC := Vec3.zero
      let mut sumW : Float := 0.0

      for ky in [0:5] do
        let wy := kernel1D[ky]!
        let oy : Int := (Int.ofNat ky - 2) * stepI
        let ny := Int.toNat (max 0 (min (hi - 1) (yi + oy)))
        for kx in [0:5] do
          let kWeight := wy * kernel1D[kx]!
          let ox : Int := (Int.ofNat kx - 2) * stepI
          let nx := Int.toNat (max 0 (min (wi - 1) (xi + ox)))
          let qIdx := ny * w + nx
          if qIdx == centerIdx then
            sumC := sumC + c0 * kWeight
            sumW := sumW + kWeight
          else
            let cq := readVec3Buf srcColor qIdx
            let aq := readVec3Buf albedo qIdx
            let nq := readVec3Buf normal qIdx
            -- Normal edge-stopping weight (`max(0, n0·nq)^24`)
            let ndot := fmax 0.0 (Vec3.dot n0 nq)
            let ndot2 := ndot * ndot
            let ndot4 := ndot2 * ndot2
            let ndot8 := ndot4 * ndot4
            let wNorm := ndot8 * ndot8 * ndot8
            if wNorm > 1.0e-4 then
              let dAlbSq := Vec3.lenSq (a0 - aq)
              let dLum := lum0 - Vec3.luminance cq
              let wExp := Float.exp (-(dAlbSq * invSigmaA2 + dLum * dLum * invSigmaC2))
              let wTotal := kWeight * wNorm * wExp
              sumC := sumC + cq * wTotal
              sumW := sumW + wTotal

      let filtered := if sumW > 1.0e-12 then sumC * (1.0 / sumW) else c0
      dst := dst.push filtered.x
      dst := dst.push filtered.y
      dst := dst.push filtered.z
  return dst

/-- Multi-scale 3-level (`step = 1, 2, 4`) G-buffer-guided À-Trous denoiser. -/
def denoiseFrameBuffer (fb : FrameBuffer) (strength : Float := 0.82) : FrameBuffer :=
  let s := fclamp01 strength
  if s <= 1.0e-4 then
    fb
  else
    let pass1 := atrousPass fb.width fb.height 1 fb.color fb.albedo fb.normal 0.65
    let pass2 := atrousPass fb.width fb.height 2 pass1    fb.albedo fb.normal 0.42
    let pass3 := atrousPass fb.width fb.height 4 pass2    fb.albedo fb.normal 0.28
    -- Blend gently with raw buffer to retain crisp micro-grain & specular sparkles
    let blended := Id.run do
      let n := fb.color.size
      let mut out := FloatArray.emptyWithCapacity n
      for i in [0:n] do
        let u := USize.ofNat i
        let rawV := fget fb.color u
        let denV := fget pass3 u
        out := out.push (flerp rawV denV s)
      return out
    { fb with color := blended }

/-! ## ACES Narkowicz Filmic Tone Curve & IEC sRGB Conversion -/

@[always_inline] def acesToneChannel (x : Float) : Float :=
  let v := fmax 0.0 x
  fclamp01 ((v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14))

@[always_inline] def linearToSRGB (c : Float) : Float :=
  let v := fclamp01 c
  if v <= 0.0031308 then
    12.92 * v
  else
    1.055 * Float.pow v (1.0 / 2.4) - 0.055

@[always_inline] def float01ToByte (c : Float) : UInt8 :=
  let scaled := fclamp (c * 255.0 + 0.5) 0.0 255.0
  scaled.toUInt8

/-- Convert linear HDR `FrameBuffer` to 8-bit sRGB `ByteArray` (`width * height * 3` RGB). -/
def tonemapToSRGBBytes (fb : FrameBuffer) (exposure : Float := 1.0) : ByteArray := Id.run do
  let numPix := fb.width * fb.height
  let mut bytes := ByteArray.emptyWithCapacity (numPix * 3)
  let invW := if fb.width > 0 then 1.0 / fb.width.toFloat else 1.0
  let invH := if fb.height > 0 then 1.0 / fb.height.toFloat else 1.0

  for y in [0:fb.height] do
    let ny := (y.toFloat + 0.5) * invH - 0.5
    for x in [0:fb.width] do
      let nx := (x.toFloat + 0.5) * invW - 0.5
      -- Subtle optical lens vignette (very gentle: ~7% at far corners)
      let r2 := nx * nx + ny * ny
      let vignette := 1.0 - 0.14 * r2
      let mult := exposure * vignette
      let c := readVec3Buf fb.color (y * fb.width + x)
      let r := float01ToByte (linearToSRGB (acesToneChannel (c.x * mult)))
      let g := float01ToByte (linearToSRGB (acesToneChannel (c.y * mult)))
      let b := float01ToByte (linearToSRGB (acesToneChannel (c.z * mult)))
      bytes := bytes.push r
      bytes := bytes.push g
      bytes := bytes.push b
  return bytes

end TheMeanLeanRayTracingMachine
