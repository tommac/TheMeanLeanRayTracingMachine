/-
  TheMeanLeanRayTracingMachine.EnvMap
  100% Pure-Lean Radiance `.hdr` (RGBE) Environment Map Encoder, Parser (including
  planar adaptive RLE scanline decompression), Bilinear Equirectangular Lookup, and
  2D Marginal/Conditional CDF Importance Sampler for Veach MIS Image-Based Lighting.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material

namespace TheMeanLeanRayTracingMachine

open FastArray

structure EnvMapData where
  width       : Nat        := 0
  height      : Nat        := 0
  pixels      : FloatArray := FloatArray.empty  -- `width * height * 3` linear HDR RGB
  marginalCdf : FloatArray := FloatArray.empty  -- `height + 1` CDF over rows `[0..1]`
  condCdf     : FloatArray := FloatArray.empty  -- `height * (width + 1)` CDF per row `[0..1]`
  totalWeight : Float      := 0.0
  intensity   : Float      := 1.0
  deriving Inhabited

namespace EnvMapData

def empty : EnvMapData := {}

@[always_inline] def isActive (env : @& EnvMapData) : Bool :=
  env.width > 0 && env.height > 0 && env.totalWeight > 1.0e-9

end EnvMapData

/-! ## Build 2D Piecewise-Constant Marginal & Conditional CDFs (`sin(theta) * luminance`) -/

def buildEnvMapFromPixels (width height : Nat) (pixels : FloatArray) (intensity : Float := 1.0) : EnvMapData := Id.run do
  if width == 0 || height == 0 || pixels.size < width * height * 3 then
    return EnvMapData.empty

  let mut condCdf := FloatArray.emptyWithCapacity (height * (width + 1))
  let mut rowWeights := FloatArray.emptyWithCapacity height
  let mut totalSum : Float := 0.0

  for y in [0:height] do
    let theta := pi * (y.toFloat + 0.5) / height.toFloat
    let sinTheta := fmax 1.0e-6 (Float.sin theta)
    condCdf := condCdf.push 0.0
    let mut rowAcc : Float := 0.0
    for x in [0:width] do
      let base := USize.ofNat ((y * width + x) * 3)
      let r := fget pixels base
      let g := fget pixels (base + 1)
      let b := fget pixels (base + 2)
      let lum := fmax 1.0e-6 (0.2126 * r + 0.7152 * g + 0.0722 * b)
      rowAcc := rowAcc + lum * sinTheta
      condCdf := condCdf.push rowAcc
    -- Normalize row conditional CDF to `[0, 1]`
    let invRow := if rowAcc > 1.0e-12 then 1.0 / rowAcc else 0.0
    let rowBase := y * (width + 1)
    for x in [1:width + 1] do
      let idx := USize.ofNat (rowBase + x)
      let v := if x == width then 1.0 else (fget condCdf idx) * invRow
      condCdf := fset condCdf idx v
    rowWeights := rowWeights.push rowAcc
    totalSum := totalSum + rowAcc

  let mut marginalCdf := FloatArray.emptyWithCapacity (height + 1)
  marginalCdf := marginalCdf.push 0.0
  let mut colAcc : Float := 0.0
  for y in [0:height] do
    colAcc := colAcc + fget rowWeights (USize.ofNat y)
    marginalCdf := marginalCdf.push colAcc
  let invTotal := if colAcc > 1.0e-12 then 1.0 / colAcc else 0.0
  for y in [1:height + 1] do
    let idx := USize.ofNat y
    let v := if y == height then 1.0 else (fget marginalCdf idx) * invTotal
    marginalCdf := fset marginalCdf idx v

  let cellAreaUV := 1.0 / (width.toFloat * height.toFloat)
  return {
    width := width
    height := height
    pixels := pixels
    marginalCdf := marginalCdf
    condCdf := condCdf
    totalWeight := totalSum * cellAreaUV
    intensity := intensity
  }

/-! ## Equirectangular Direction Mapping, Evaluation & 2D CDF Binary-Search Sampling -/

/-- Map unit direction `dir` to equirectangular `(u, v) ∈ [0, 1)^2` and `sinTheta`. -/
@[always_inline] def dirToEquirectUV (dir : Vec3) : Float × Float × Float :=
  let cy := fclamp dir.y (-1.0) 1.0
  let theta := Float.acos cy
  let sinTheta := Float.sqrt (fmax 1.0e-10 (1.0 - cy * cy))
  let phi := Float.atan2 dir.z dir.x
  let uRaw := (phi + pi) * invTwoPi
  let u := uRaw - Float.floor uRaw
  let v := fclamp01 (theta * invPi)
  (u, v, sinTheta)

@[always_inline] def equirectUVToDir (u v : Float) : Vec3 × Float :=
  let theta := v * pi
  let phi := u * twoPi - pi
  let sinTheta := Float.sin theta
  let cosTheta := Float.cos theta
  (⟨sinTheta * Float.cos phi, cosTheta, sinTheta * Float.sin phi⟩, fmax 1.0e-8 sinTheta)

/-- Bilinearly sample equirectangular HDR environment radiance along `dir`. -/
@[inline] def evalEnvMap (env : @& EnvMapData) (dir : Vec3) : Vec3 :=
  let w := env.width
  let h := env.height
  if w == 0 || h == 0 then
    Vec3.zero
  else
    let (u, v, _) := dirToEquirectUV dir
    let fx := u * w.toFloat - 0.5
    let fy := fclamp (v * h.toFloat - 0.5) 0.0 (h.toFloat - 1.0001)
    let x0Raw := Float.floor fx
    let tx := fx - x0Raw
    let x0 := ((Int.ofNat (x0Raw + w.toFloat * 2.0).toUInt64.toNat).toNat) % w
    let x1 := (x0 + 1) % w
    let y0 := Nat.min (h - 1) fy.toUInt64.toNat
    let y1 := Nat.min (h - 1) (y0 + 1)
    let ty := fy - y0.toFloat
    let readPix := fun (px py : Nat) =>
      let b := USize.ofNat ((py * w + px) * 3)
      Vec3.mk (fget env.pixels b) (fget env.pixels (b + 1)) (fget env.pixels (b + 2))
    let c00 := readPix x0 y0
    let c10 := readPix x1 y0
    let c01 := readPix x0 y1
    let c11 := readPix x1 y1
    let top := Vec3.lerp c00 c10 tx
    let bot := Vec3.lerp c01 c11 tx
    (Vec3.lerp top bot ty) * env.intensity

/-- Solid-angle PDF `p_env(dir)` matching `sampleEnvMapDir` for Veach MIS. -/
@[inline] def evalEnvMapPdf (env : @& EnvMapData) (dir : Vec3) : Float :=
  let w := env.width
  let h := env.height
  if w == 0 || h == 0 || env.totalWeight <= 1.0e-12 then
    0.0
  else
    let (u, v, sinTheta) := dirToEquirectUV dir
    let ix := Nat.min (w - 1) (u * w.toFloat).toUInt64.toNat
    let iy := Nat.min (h - 1) (v * h.toFloat).toUInt64.toNat
    let rowTheta := pi * (iy.toFloat + 0.5) / h.toFloat
    let rowSin := fmax 1.0e-6 (Float.sin rowTheta)
    let base := USize.ofNat ((iy * w + ix) * 3)
    let r := fget env.pixels base
    let g := fget env.pixels (base + 1)
    let b := fget env.pixels (base + 2)
    let lum := fmax 1.0e-6 (0.2126 * r + 0.7152 * g + 0.0722 * b)
    let pdfUV := (lum * rowSin) / env.totalWeight
    pdfUV / (2.0 * pi * pi * fmax 1.0e-6 sinTheta)

private partial def binarySearchCdf (cdf : @& FloatArray) (offset : USize) (lo hi : USize) (u : Float) : USize :=
  if lo + 1 >= hi then
    lo
  else
    let mid := lo + (hi - lo) / 2
    if fget cdf (offset + mid) <= u then
      binarySearchCdf cdf offset mid hi u
    else
      binarySearchCdf cdf offset lo mid u

/-- Importance-sample an incoming light direction `(wi, pdfOmega, radiance)` from `env` in `O(log W + log H)`. -/
@[inline] def sampleEnvMapDir (env : @& EnvMapData) (u1 u2 : Float) : Vec3 × Float × Vec3 :=
  let w := env.width
  let h := env.height
  if w == 0 || h == 0 || env.totalWeight <= 1.0e-12 then
    (⟨0.0, 1.0, 0.0⟩, 0.0, Vec3.zero)
  else
    let hU := USize.ofNat h
    let wU := USize.ofNat w
    let row := binarySearchCdf env.marginalCdf 0 0 hU u1
    let m0 := fget env.marginalCdf row
    let m1 := fget env.marginalCdf (row + 1)
    let dv := if m1 > m0 + 1.0e-12 then (u1 - m0) / (m1 - m0) else 0.5

    let rowOff := row * (wU + 1)
    let col := binarySearchCdf env.condCdf rowOff 0 wU u2
    let c0 := fget env.condCdf (rowOff + col)
    let c1 := fget env.condCdf (rowOff + col + 1)
    let du := if c1 > c0 + 1.0e-12 then (u2 - c0) / (c1 - c0) else 0.5

    let uCoord := (col.toUInt64.toFloat + fclamp01 du) / w.toFloat
    let vCoord := (row.toUInt64.toFloat + fclamp01 dv) / h.toFloat
    let (wi, sinTheta) := equirectUVToDir uCoord vCoord
    let pRow := fmax 0.0 (m1 - m0)
    let pCol := fmax 0.0 (c1 - c0)
    let pdfUV := (pRow * pCol) * (w.toFloat * h.toFloat)
    let pdfOmega := pdfUV / (2.0 * pi * pi * sinTheta)
    let rad := evalEnvMap env wi
    (wi, pdfOmega, rad)

/-! ## Pure-Lean Radiance `.hdr` (`#?RADIANCE` RGBE) Parser & Encoder -/

@[always_inline] private def rgbeToLinear (r g b e : UInt8) : Vec3 :=
  if e == 0 then
    Vec3.zero
  else
    let expInt : Int := Int.ofNat e.toNat - 136
    let scale := Float.pow 2.0 (if expInt >= 0 then expInt.toNat.toFloat else -((-expInt).toNat.toFloat))
    ⟨(r.toFloat + 0.5) * scale, (g.toFloat + 0.5) * scale, (b.toFloat + 0.5) * scale⟩

private def linearToRgbe (c : Vec3) : UInt8 × UInt8 × UInt8 × UInt8 := Id.run do
  let v := fmax c.x (fmax c.y c.z)
  if v < 1.0e-32 then
    return (0, 0, 0, 0)
  else
    let log2v := Float.log v / Float.log 2.0
    let eInt : Int := Int.ofNat (Float.floor (log2v + 129.0) + 256.0).toUInt64.toNat - 256
    if eInt <= 0 then
      return (0, 0, 0, 0)
    else if eInt >= 255 then
      return (255, 255, 255, 255)
    else
      let eNat := eInt.toNat
      let shift : Int := Int.ofNat eNat - 136
      let denom := Float.pow 2.0 (if shift >= 0 then shift.toNat.toFloat else -((-shift).toNat.toFloat))
      let mult := if denom > 0.0 then 1.0 / denom else 0.0
      let r8 := (fclamp (c.x * mult) 0.0 255.0).toUInt8
      let g8 := (fclamp (c.y * mult) 0.0 255.0).toUInt8
      let b8 := (fclamp (c.z * mult) 0.0 255.0).toUInt8
      return (r8, g8, b8, UInt8.ofNat eNat)

/-- Encode an `EnvMapData` (or raw `width × height` HDR float buffer) into a valid Radiance `.hdr` file. -/
def encodeRadianceHDR (width height : Nat) (pixels : FloatArray) : ByteArray := Id.run do
  let header := s!"#?RADIANCE\nFORMAT=32-bit_rle_rgbe\n\n-Y {height} +X {width}\n".toUTF8
  let mut out := ByteArray.emptyWithCapacity (header.size + width * height * 4 + height * 8)
  out := out ++ header
  -- Use uncompressed RGBE for ultra-small widths (<8) or clean Radiance adaptive RLE for width ∈ [8, 32767]
  if width < 8 || width > 32767 then
    for i in [0 : width * height] do
      let base := USize.ofNat (i * 3)
      let (r, g, b, e) := linearToRgbe ⟨fget pixels base, fget pixels (base + 1), fget pixels (base + 2)⟩
      out := (((out.push r).push g).push b).push e
  else
    for y in [0:height] do
      -- Adaptive RLE scanline header: `2, 2, (width >>> 8), (width &&& 0xFF)`
      out := out.push 2
      out := out.push 2
      out := out.push ((width >>> 8) &&& 0xFF).toUInt8
      out := out.push (width &&& 0xFF).toUInt8
      let mut chR := ByteArray.emptyWithCapacity width
      let mut chG := ByteArray.emptyWithCapacity width
      let mut chB := ByteArray.emptyWithCapacity width
      let mut chE := ByteArray.emptyWithCapacity width
      for x in [0:width] do
        let base := USize.ofNat ((y * width + x) * 3)
        let (r, g, b, e) := linearToRgbe ⟨fget pixels base, fget pixels (base + 1), fget pixels (base + 2)⟩
        chR := chR.push r; chG := chG.push g; chB := chB.push b; chE := chE.push e
      -- Write literal chunks of <= 128 bytes per planar channel (valid RFC/Radiance RLE stream!)
      for ch in #[chR, chG, chB, chE] do
        let mut pos : Nat := 0
        while pos < width do
          let chunk := Nat.min 127 (width - pos)
          out := out.push (UInt8.ofNat chunk)
          out := ByteArray.copySlice ch pos out out.size chunk false
          pos := pos + chunk
  return out

def writeRadianceHDR (path : System.FilePath) (width height : Nat) (pixels : FloatArray) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path (encodeRadianceHDR width height pixels)

/-- Parse a Radiance `.hdr` (`#?RADIANCE` / `#?RGBE`) binary buffer (both uncompressed and planar RLE!). -/
def decodeRadianceHDR (bytes : ByteArray) (intensity : Float := 1.0) : Except String EnvMapData := Id.run do
  let n := bytes.size
  if n < 16 then
    return .error "HDR file too small"

  -- 1. Scan past blank line (`\n\n` or `\r\n\r\n`), then read resolution line `-Y <H> +X <W>\n`
  let mut pos : Nat := 0
  let mut foundBlank := false
  while pos + 1 < n && !foundBlank do
    let b0 := bget bytes (USize.ofNat pos)
    let b1 := bget bytes (USize.ofNat (pos + 1))
    if b0 == 10 && b1 == 10 then
      pos := pos + 2
      foundBlank := true
    else if pos + 3 < n && b0 == 13 && b1 == 10 &&
            bget bytes (USize.ofNat (pos + 2)) == 13 && bget bytes (USize.ofNat (pos + 3)) == 10 then
      pos := pos + 4
      foundBlank := true
    else
      pos := pos + 1

  if !foundBlank || pos >= n then
    return .error "HDR header missing blank-line separator"

  let resStart := pos
  while pos < n && bget bytes (USize.ofNat pos) != 10 do
    pos := pos + 1
  if pos >= n then
    return .error "HDR missing resolution line"

  let resBytes := bytes.extract resStart pos
  pos := pos + 1 -- advance to first binary scanline byte!
  let resLine := (String.fromUTF8? resBytes).getD "" |>.trimAscii.toString
  let parts := (resLine.splitOn " ").filter (fun s => !s.isEmpty)
  -- Standard format: `-Y <height> +X <width>` (or `+X <w> -Y <h>`)
  let mut width : Nat := 0
  let mut height : Nat := 0
  if parts.length >= 4 then
    if parts[0]! == "-Y" || parts[0]! == "+Y" then
      height := (parts[1]!.toNat?).getD 0
      width  := (parts[3]!.toNat?).getD 0
    else if parts[0]! == "+X" || parts[0]! == "-X" then
      width  := (parts[1]!.toNat?).getD 0
      height := (parts[3]!.toNat?).getD 0

  if width == 0 || height == 0 then
    return .error s!"Unsupported HDR resolution header: `{resLine}`"

  let mut pixels := FloatArray.emptyWithCapacity (width * height * 3)
  let mut scanBuf := ByteArray.mk (Array.replicate (width * 4) 0)

  for _ in [0:height] do
    if pos + 4 > n then
      return .error "Unexpected EOF inside HDR scanlines"
    let h0 := bget bytes (USize.ofNat pos)
    let h1 := bget bytes (USize.ofNat (pos + 1))
    let h2 := bget bytes (USize.ofNat (pos + 2))
    let h3 := bget bytes (USize.ofNat (pos + 3))
    let rleWidth := (h2.toNat <<< 8) ||| h3.toNat
    if h0 == 2 && h1 == 2 && rleWidth == width && width >= 8 && width <= 32767 then
      -- Adaptive planar RLE scanline
      pos := pos + 4
      for ch in [0:4] do
        let mut x : Nat := 0
        while x < width do
          if pos >= n then
            return .error "Unexpected EOF in HDR RLE stream"
          let code := (bget bytes (USize.ofNat pos)).toNat
          pos := pos + 1
          if code > 128 then
            let runLen := code - 128
            if pos >= n || x + runLen > width then
              return .error "Corrupt HDR RLE run length"
            let val := bget bytes (USize.ofNat pos)
            pos := pos + 1
            for k in [0:runLen] do
              scanBuf := bset scanBuf (USize.ofNat ((x + k) * 4 + ch)) val
            x := x + runLen
          else
            let litLen := code
            if litLen == 0 || pos + litLen > n || x + litLen > width then
              return .error "Corrupt HDR RLE literal run"
            for k in [0:litLen] do
              let val := bget bytes (USize.ofNat (pos + k))
              scanBuf := bset scanBuf (USize.ofNat ((x + k) * 4 + ch)) val
            pos := pos + litLen
            x := x + litLen
      for x in [0:width] do
        let sb := USize.ofNat (x * 4)
        let c := rgbeToLinear (bget scanBuf sb) (bget scanBuf (sb + 1)) (bget scanBuf (sb + 2)) (bget scanBuf (sb + 3))
        pixels := ((pixels.push c.x).push c.y).push c.z
    else
      -- Flat uncompressed 4-byte RGBE scanline
      if pos + width * 4 > n then
        return .error "Unexpected EOF in uncompressed HDR scanline"
      for x in [0:width] do
        let sb := USize.ofNat (pos + x * 4)
        let c := rgbeToLinear (bget bytes sb) (bget bytes (sb + 1)) (bget bytes (sb + 2)) (bget bytes (sb + 3))
        pixels := ((pixels.push c.x).push c.y).push c.z
      pos := pos + width * 4

  return .ok (buildEnvMapFromPixels width height pixels intensity)

def loadRadianceHDR (path : System.FilePath) (intensity : Float := 1.0) : IO EnvMapData := do
  let bytes ← IO.FS.readBinFile path
  match decodeRadianceHDR bytes intensity with
  | .ok env => return env
  | .error msg => throw <| IO.userError s!"Failed to load `{path}`: {msg}"

/-- Procedural Studio Softbox + Sunset Horizon HDRI Environment Probe (`256 × 128`)
    for out-of-the-box `.hdr` file generation, IBL rendering, and 2D-CDF self-testing! -/
def generateProceduralStudioHDR (width : Nat := 256) (height : Nat := 128) : EnvMapData := Id.run do
  let mut pix := FloatArray.emptyWithCapacity (width * height * 3)
  let keyDir  := Vec3.normalize ⟨-0.55, 0.52, 0.65⟩
  let rimDir  := Vec3.normalize ⟨0.68, 0.38, -0.62⟩
  let fillDir := Vec3.normalize ⟨0.15, 0.88, 0.45⟩
  for y in [0:height] do
    let v := (y.toFloat + 0.5) / height.toFloat
    for x in [0:width] do
      let u := (x.toFloat + 0.5) / width.toFloat
      let (d, _) := equirectUVToDir u v
      -- Twilight sky + warm horizon + dark studio floor
      let base :=
        if d.y >= 0.0 then
          let t := Float.pow d.y 0.55
          Vec3.lerp ⟨0.42, 0.36, 0.52⟩ ⟨0.06, 0.10, 0.24⟩ t
        else
          Vec3.lerp ⟨0.18, 0.16, 0.22⟩ ⟨0.03, 0.03, 0.05⟩ (fclamp01 (-d.y * 3.0))
      -- Softbox 1: Warm key panel
      let kDot := fmax 0.0 (Vec3.dot d keyDir)
      let keyLight := if kDot > 0.94 then Vec3.mk 22.0 17.5 12.5 * smoothstep01 ((kDot - 0.94) / 0.05) else Vec3.zero
      -- Softbox 2: Cyan-blue rim panel
      let rDot := fmax 0.0 (Vec3.dot d rimDir)
      let rimLight := if rDot > 0.95 then Vec3.mk 8.5 16.5 26.0 * smoothstep01 ((rDot - 0.95) / 0.04) else Vec3.zero
      -- Softbox 3: Overhead neutral studio strip
      let fDot := fmax 0.0 (Vec3.dot d fillDir)
      let fillLight := if fDot > 0.965 then Vec3.mk 14.0 14.5 16.0 * smoothstep01 ((fDot - 0.965) / 0.03) else Vec3.zero
      let c := base + keyLight + rimLight + fillLight
      pix := ((pix.push c.x).push c.y).push c.z
  return buildEnvMapFromPixels width height pix 1.0

end TheMeanLeanRayTracingMachine
