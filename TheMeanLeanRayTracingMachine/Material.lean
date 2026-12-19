/-
  TheMeanLeanRayTracingMachine.Material
  Physically-based materials:
  - Lambertian Diffuse
  - Trowbridge-Reitz GGX Microfacet Conductors
  - Dielectric Glass & Crystals with Cauchy Chromatic Dispersion & Beer-Lambert Absorption
  - Clearcoat Ceramic / Lacquered Surfaces
  - Airy Thin-Film Optical Interference (Iridescent Dichroic Metal / Soap-Bubble Film)
  - Blackbody Emissive Area Lights
  Plus procedural 3D textures (Checker, Carrara Marble 5-octave FBM, Precision Grid, Rings).
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math

namespace TheMeanLeanRayTracingMachine

open FastArray

inductive MatKind where
  | lambertian : MatKind
  | metal      : MatKind
  | dielectric : MatKind
  | clearcoat  : MatKind
  | emissive   : MatKind
  | thinFilm   : MatKind
  deriving Repr, BEq, Inhabited

inductive TexKind where
  | solid   : TexKind
  | checker : TexKind
  | marble  : TexKind
  | grid    : TexKind
  | rings   : TexKind
  deriving Repr, BEq, Inhabited

@[always_inline] def MatKind.toCode : MatKind → UInt32
  | .lambertian => 0
  | .metal      => 1
  | .dielectric => 2
  | .clearcoat  => 3
  | .emissive   => 4
  | .thinFilm   => 5

@[always_inline] def TexKind.toCode : TexKind → UInt32
  | .solid   => 0
  | .checker => 1
  | .marble  => 2
  | .grid    => 3
  | .rings   => 4

structure MaterialDesc where
  kind      : MatKind := .lambertian
  tex       : TexKind := .solid
  color1    : Vec3    := ⟨0.8, 0.8, 0.8⟩
  color2    : Vec3    := ⟨0.1, 0.1, 0.1⟩  -- secondary texture color or Beer-Lambert sigma_a
  roughness : Float   := 0.0
  ior       : Float   := 1.5
  texScale  : Float   := 1.0              -- texture scale, Cauchy dispersion (dielectric), or film thickness nm (thinFilm)
  emission  : Vec3    := Vec3.zero
  deriving Repr, Inhabited

namespace MaterialDesc

def diffuse (albedo : Vec3) : MaterialDesc :=
  { kind := .lambertian, color1 := albedo }

def checker (c1 c2 : Vec3) (scale : Float := 1.5) : MaterialDesc :=
  { kind := .lambertian, tex := .checker, color1 := c1, color2 := c2, texScale := scale }

def marble (vein stone : Vec3) (scale : Float := 1.2) : MaterialDesc :=
  { kind := .lambertian, tex := .marble, color1 := stone, color2 := vein, texScale := scale }

def marbleClearcoat (vein stone : Vec3) (scale : Float := 1.2) (roughness : Float := 0.04) : MaterialDesc :=
  { kind := .clearcoat, tex := .marble, color1 := stone, color2 := vein,
    roughness := roughness, ior := 1.52, texScale := scale }

def gridFloor (base line : Vec3) (scale : Float := 1.0) (roughness : Float := 0.06) : MaterialDesc :=
  { kind := .clearcoat, tex := .grid, color1 := base, color2 := line,
    roughness := roughness, ior := 1.48, texScale := scale }

def metal (f0 : Vec3) (roughness : Float := 0.02) : MaterialDesc :=
  { kind := .metal, color1 := f0, roughness := fclamp01 roughness }

def glass (ior : Float := 1.52) (absorption : Vec3 := Vec3.zero)
    (tint : Vec3 := Vec3.one) (roughness : Float := 0.0) (dispersion : Float := 0.0) : MaterialDesc :=
  { kind := .dielectric, color1 := tint, color2 := absorption,
    roughness := fclamp01 roughness, ior := ior, texScale := fmax 0.0 dispersion }

def dispersiveCrystal (ior : Float := 2.417) (dispersion : Float := 0.055)
    (absorption : Vec3 := Vec3.zero) : MaterialDesc :=
  { kind := .dielectric, color1 := Vec3.one, color2 := absorption,
    roughness := 0.0, ior := ior, texScale := dispersion }

def thinFilmIridescent (baseF0 : Vec3 := ⟨0.55, 0.58, 0.64⟩) (thicknessNm : Float := 410.0)
    (filmIOR : Float := 1.65) (roughness : Float := 0.035) (swirl : Bool := true) : MaterialDesc :=
  { kind := .thinFilm, tex := if swirl then .marble else .solid,
    color1 := baseF0, roughness := fclamp01 roughness, ior := filmIOR, texScale := thicknessNm }

def clearcoat (albedo : Vec3) (roughness : Float := 0.03) (ior : Float := 1.5) : MaterialDesc :=
  { kind := .clearcoat, color1 := albedo, roughness := fclamp01 roughness, ior := ior }

def light (emission : Vec3) : MaterialDesc :=
  { kind := .emissive, color1 := emission, emission := emission }

end MaterialDesc

/-! ## Procedural 3D Lattice Value Noise & FBM Turbulence (Unboxed UInt64 Lattice) -/

@[always_inline] def latticeNoise (ux uy uz : UInt64) : Float :=
  let h := hashU64 (ux * 0x9E3779B185EBCA87 ^^^ (uy * 0xC2B2AE3D27D4EB4F) ^^^ (uz * 0x165667B19E3779F9))
  (h >>> 11).toFloat * (1.0 / 9007199254740992.0)

@[always_inline] def smoothstep01 (t : Float) : Float :=
  t * t * (3.0 - 2.0 * t)

def valueNoise3D (p : Vec3) : Float :=
  let fx := Float.floor p.x
  let fy := Float.floor p.y
  let fz := Float.floor p.z
  let tx := smoothstep01 (p.x - fx)
  let ty := smoothstep01 (p.y - fy)
  let tz := smoothstep01 (p.z - fz)
  let ix : UInt64 := (fx + 1048576.0).toUInt64
  let iy : UInt64 := (fy + 1048576.0).toUInt64
  let iz : UInt64 := (fz + 1048576.0).toUInt64
  let c000 := latticeNoise ix iy iz
  let c100 := latticeNoise (ix + 1) iy iz
  let c010 := latticeNoise ix (iy + 1) iz
  let c110 := latticeNoise (ix + 1) (iy + 1) iz
  let c001 := latticeNoise ix iy (iz + 1)
  let c101 := latticeNoise (ix + 1) iy (iz + 1)
  let c011 := latticeNoise ix (iy + 1) (iz + 1)
  let c111 := latticeNoise (ix + 1) (iy + 1) (iz + 1)
  let x00 := flerp c000 c100 tx
  let x10 := flerp c010 c110 tx
  let x01 := flerp c001 c101 tx
  let x11 := flerp c011 c111 tx
  let y0 := flerp x00 x10 ty
  let y1 := flerp x01 x11 ty
  flerp y0 y1 tz

def fbmTurbulence (p : Vec3) : Float :=
  let n0 := Float.abs (2.0 * valueNoise3D p - 1.0)
  let p1 := p * 2.03
  let n1 := 0.5 * Float.abs (2.0 * valueNoise3D p1 - 1.0)
  let p2 := p1 * 2.01
  let n2 := 0.25 * Float.abs (2.0 * valueNoise3D p2 - 1.0)
  let p3 := p2 * 2.02
  let n3 := 0.125 * Float.abs (2.0 * valueNoise3D p3 - 1.0)
  let p4 := p3 * 2.01
  let n4 := 0.0625 * Float.abs (2.0 * valueNoise3D p4 - 1.0)
  n0 + n1 + n2 + n3 + n4

/-- Evaluate surface albedo color from procedural texture code `(0..4)`. -/
@[inline] def evalProceduralColor (texCode : UInt32) (c1 c2 : Vec3) (scale : Float) (hitP : Vec3) : Vec3 :=
  if texCode == 0 then
    c1
  else if texCode == 1 then
    let sx := Float.floor (hitP.x * scale + 1.0e-4)
    let sy := Float.floor ((hitP.y + 1.0e-3) * scale)
    let sz := Float.floor (hitP.z * scale + 1.0e-4)
    let parity := (sx + sy + sz) * 0.5
    if Float.abs (parity - Float.floor parity) < 0.25 then c1 else c2
  else if texCode == 2 then
    let turb := fbmTurbulence (hitP * scale)
    let phase := hitP.x * scale * 1.7 + hitP.y * scale * 0.9 + hitP.z * scale * 1.3 + 5.5 * turb
    let wave := 0.5 * (1.0 + Float.sin phase)
    let sharpVein := Float.pow wave 3.5
    Vec3.lerp c1 c2 sharpVein
  else if texCode == 3 then
    let gx := Float.abs (hitP.x * scale - Float.floor (hitP.x * scale + 0.5))
    let gz := Float.abs (hitP.z * scale - Float.floor (hitP.z * scale + 0.5))
    let lineDist := fmin gx gz
    let lineMask := if lineDist < 0.022 then 1.0 - (lineDist / 0.022) else 0.0
    let cx := Float.floor (hitP.x * scale)
    let cz := Float.floor (hitP.z * scale)
    let p := (cx + cz) * 0.5
    let base := if Float.abs (p - Float.floor p) < 0.25 then c1 else c1 * 0.84
    Vec3.lerp base c2 (smoothstep01 lineMask)
  else
    let r := Float.sqrt (hitP.x * hitP.x + hitP.z * hitP.z) * scale
    let w := 0.5 * (1.0 + Float.sin (r * twoPi))
    Vec3.lerp c1 c2 w

/-- Schlick's Fresnel approximation for dielectrics (`f0` scalar). -/
@[always_inline] def schlickScalar (cosTheta : Float) (refIdx : Float) : Float :=
  let r0 := (1.0 - refIdx) / (1.0 + refIdx)
  let r0Sq := r0 * r0
  let c := fclamp01 (1.0 - cosTheta)
  let c2 := c * c
  r0Sq + (1.0 - r0Sq) * (c2 * c2 * c)

/-- Schlick's RGB Fresnel approximation for conductors (`F0 : Vec3`). -/
@[always_inline] def schlickVec3 (cosTheta : Float) (f0 : Vec3) : Vec3 :=
  let c := fclamp01 (1.0 - cosTheta)
  let c5 := c * c * c * c * c
  ⟨f0.x + (1.0 - f0.x) * c5,
   f0.y + (1.0 - f0.y) * c5,
   f0.z + (1.0 - f0.z) * c5⟩

/-- Airy Thin-Film Optical Interference reflectance across R (650nm), G (532nm), B (450nm).
    Guaranteed strictly bounded in `[0, 1]^3` for energy conservation! -/
@[always_inline] def evalThinFilmReflectance (cosThetaI : Float) (baseF0 : Vec3)
    (filmIOR thicknessNm : Float) : Vec3 :=
  let nFilm := fmax 1.05 filmIOR
  let sin2I := fmax 0.0 (1.0 - cosThetaI * cosThetaI)
  let sin2T := sin2I / (nFilm * nFilm)
  let cosT  := Float.sqrt (fmax 0.0 (1.0 - sin2T))
  -- Optical path difference = 2 * n_film * d * cos(theta_t) + half-wave pi shift
  let opd := 2.0 * nFilm * thicknessNm * cosT
  let ir := 0.5 + 0.5 * Float.cos (twoPi * opd / 650.0 + pi)
  let ig := 0.5 + 0.5 * Float.cos (twoPi * opd / 532.0 + pi)
  let ib := 0.5 + 0.5 * Float.cos (twoPi * opd / 450.0 + pi)
  let baseF := schlickVec3 cosThetaI baseF0
  ⟨fclamp01 (0.25 * baseF.x + 0.75 * ir * (0.35 + 0.65 * baseF.x)),
   fclamp01 (0.25 * baseF.y + 0.75 * ig * (0.35 + 0.65 * baseF.y)),
   fclamp01 (0.25 * baseF.z + 0.75 * ib * (0.35 + 0.65 * baseF.z))⟩

/-- Veach's balanced Power Heuristic (`beta = 2`) for Multiple Importance Sampling. -/
@[always_inline] def misPowerWeight (pdfA pdfB : Float) : Float :=
  let a2 := pdfA * pdfA
  let b2 := pdfB * pdfB
  let denom := a2 + b2
  if denom > 1.0e-30 then a2 / denom else 0.0

end TheMeanLeanRayTracingMachine
