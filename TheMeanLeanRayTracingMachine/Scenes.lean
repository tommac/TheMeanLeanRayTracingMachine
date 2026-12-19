/-
  TheMeanLeanRayTracingMachine.Scenes
  Five built-in procedural PBR showcase & benchmark scenes:
  1. `showcase` — "The Mean Lean Machine" (24K Gold smooth Torus Knot, Iridescent Thin-Film Orb,
     Dispersive Sapphire/Emerald Crystals, Beer-Lambert Hollow Ruby Glass, Carrara Marble)
  2. `cornell`  — Enclosed Cornell Box with smooth Torus Knot, Sapphire Glass, Chrome & Dispersive Diamond
  3. `galaxy`   — 15,532-Primitive Spiral Crystal Vortex (SAH BVH multi-million ray/sec stress test)
  4. `crystal`  — Crystal Cathedral Cauchy Chromatic Dispersion & Thin-Film Interference study
  5. `rtiow`    — Peter Shirley's *Ray Tracing in One Weekend* 488-sphere cover scene (exact head-to-head
     benchmark vs `kmill/lean4-raytracer` & `AntanasKal/lean4-simple-rtx`)
-/
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material
import TheMeanLeanRayTracingMachine.EnvMap
import TheMeanLeanRayTracingMachine.Geometry
import TheMeanLeanRayTracingMachine.BVH

namespace TheMeanLeanRayTracingMachine

private def orbitLookFrom (target : Vec3) (baseOffset : Vec3) (orbitRad : Float) : Vec3 :=
  let c := Float.cos orbitRad
  let s := Float.sin orbitRad
  let rx := c * baseOffset.x + s * baseOffset.z
  let rz := -s * baseOffset.x + c * baseOffset.z
  target + ⟨rx, baseOffset.y, rz⟩

/-- Scene 1 (`showcase`): Signature Hero Scene (~2,150 primitives). -/
def buildShowcaseScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}

  -- Materials
  let (b1, matFloor)     := b.addMaterial (MaterialDesc.gridFloor ⟨0.13, 0.14, 0.17⟩ ⟨0.32, 0.68, 0.95⟩ 1.0 0.05)
  b := b1
  let (b2, matMarble)    := b.addMaterial (MaterialDesc.marbleClearcoat ⟨0.16, 0.19, 0.26⟩ ⟨0.90, 0.91, 0.94⟩ 1.6 0.03)
  b := b2
  let (b3, matGold)      := b.addMaterial (MaterialDesc.metal ⟨1.00, 0.78, 0.34⟩ 0.065)
  b := b3
  let (b4, matChrome)    := b.addMaterial (MaterialDesc.metal ⟨0.96, 0.97, 0.99⟩ 0.004)
  b := b4
  let (b5, matIridescent):= b.addMaterial (MaterialDesc.thinFilmIridescent ⟨0.78, 0.76, 0.84⟩ 430.0 1.68 0.035 true)
  b := b5
  -- Colored Beer-Lambert volumetric & Cauchy-dispersive crystals!
  let (b6, matRubyGlass) := b.addMaterial (MaterialDesc.glass 1.54 ⟨0.12, 2.35, 2.60⟩ ⟨0.99, 0.95, 0.96⟩ 0.0 0.025)
  b := b6
  let (b7, matEmerald)   := b.addMaterial (MaterialDesc.glass 1.60 ⟨2.35, 0.16, 1.80⟩ ⟨0.95, 0.99, 0.96⟩ 0.0 0.045)
  b := b7
  let (b8, matSapphire)  := b.addMaterial (MaterialDesc.glass 1.76 ⟨2.40, 1.50, 0.10⟩ ⟨0.95, 0.97, 1.00⟩ 0.0 0.055)
  b := b8
  let (b9, matCobalt)    := b.addMaterial (MaterialDesc.clearcoat ⟨0.07, 0.22, 0.78⟩ 0.025 1.52)
  b := b9
  let (b10, matCrimson)  := b.addMaterial (MaterialDesc.clearcoat ⟨0.78, 0.08, 0.14⟩ 0.025 1.52)
  b := b10
  let (b11, matWarmLight):= b.addMaterial (MaterialDesc.light ⟨15.0, 12.2, 8.8⟩)
  b := b11
  let (b12, matCyanLight):= b.addMaterial (MaterialDesc.light ⟨5.8, 11.5, 16.5⟩)
  b := b12

  -- Architectural floor quad (`48m × 48m`)
  b := b.addQuad ⟨-24.0, 0.0, 24.0⟩ ⟨24.0, 0.0, 24.0⟩ ⟨24.0, 0.0, -24.0⟩ ⟨-24.0, 0.0, -24.0⟩ matFloor

  -- Central Carrara marble stepped pedestal + hovering 24K Gold (2,3) Trefoil Torus Knot (1,920 smooth tris!)
  b := b.addBox ⟨0.0, 0.14, 0.0⟩ ⟨1.25, 0.14, 1.25⟩ 0.35 matMarble
  b := b.addBox ⟨0.0, 0.36, 0.0⟩ ⟨0.88, 0.10, 0.88⟩ 0.35 matMarble
  b := b.addTorusKnot ⟨0.0, 1.58, 0.0⟩ 0.68 0.28 0.145 2 3 144 24 0.42 0.35 matGold

  -- Hero spheres & faceted crystals around the centerpiece
  b := b.addSphere ⟨-1.85, 0.88, 0.82⟩ 0.88 matRubyGlass
  -- Internal air bubble inside ruby glass sphere for hollow crystal caustic ring!
  b := b.addSphere ⟨-1.85, 0.88, 0.82⟩ (-0.42) matRubyGlass

  b := b.addSphere ⟨1.92, 0.92, 0.58⟩ 0.92 matChrome

  -- Emerald crystal octahedron on marble plinth (right foreground)
  b := b.addBox ⟨1.52, 0.16, 2.05⟩ ⟨0.52, 0.16, 0.52⟩ (-0.28) matMarble
  b := b.addCrystalOctahedron ⟨1.52, 0.88, 2.05⟩ 0.46 1.22 0.48 matEmerald

  -- Sapphire faceted icosahedron gem on marble plinth (left foreground)
  b := b.addBox ⟨-1.35, 0.14, 2.25⟩ ⟨0.48, 0.14, 0.48⟩ 0.22 matMarble
  b := b.addIcosahedron ⟨-1.35, 0.72, 2.25⟩ 0.44 0.62 matSapphire

  -- Clearcoat ceramic & brushed copper accent spheres
  b := b.addSphere ⟨-2.65, 0.52, -1.15⟩ 0.52 matCobalt
  b := b.addSphere ⟨2.55, 0.56, -1.30⟩ 0.56 matCrimson
  b := b.addSphere ⟨0.05, 0.58, 2.48⟩ 0.58 matIridescent

  -- Ring of 36 decorative micro-spheres & glowing pearls encircling the plaza
  let numRing : Nat := 36
  for i in [0:numRing] do
    let ang := twoPi * i.toFloat / numRing.toFloat
    let rad := 3.85 + 0.28 * Float.sin (ang * 3.0)
    let px := rad * Float.cos ang
    let pz := rad * Float.sin ang
    let kindMod := i % 6
    if kindMod == 0 then
      b := b.addSphere ⟨px, 0.22, pz⟩ 0.22 matWarmLight
    else if kindMod == 3 then
      b := b.addSphere ⟨px, 0.20, pz⟩ 0.20 matCyanLight
    else if kindMod == 1 then
      b := b.addSphere ⟨px, 0.26, pz⟩ 0.26 matGold
    else if kindMod == 2 then
      b := b.addSphere ⟨px, 0.25, pz⟩ 0.25 matSapphire
    else if kindMod == 4 then
      b := b.addSphere ⟨px, 0.26, pz⟩ 0.26 matChrome
    else
      b := b.addSphere ⟨px, 0.24, pz⟩ 0.24 matRubyGlass

  -- Elevated key & rim emissive orbs for crisp MIS specular highlights & soft shadows
  b := b.addSphere ⟨-3.8, 4.6, 3.6⟩ 0.85 matWarmLight
  b := b.addSphere ⟨4.2, 3.8, -2.6⟩ 0.78 matCyanLight

  let lookAt : Vec3 := ⟨0.0, 1.05, 0.35⟩
  let lookFrom := orbitLookFrom lookAt ⟨0.25, 1.55, 5.75⟩ orbitRad
  let focusD := Vec3.len (lookFrom - ⟨0.0, 1.25, 0.65⟩)

  b := { b with
    sky := {
      enabled := true
      zenithColor  := ⟨0.05, 0.11, 0.30⟩
      horizonColor := ⟨0.32, 0.42, 0.62⟩
      groundColor  := ⟨0.04, 0.05, 0.07⟩
      sunDir       := Vec3.normalize ⟨-0.55, 0.42, -0.72⟩
      sunColor     := ⟨11.0, 8.2, 5.6⟩
      sunCosRadius := 0.9991
    }
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 36.0
      aperture  := 0.055
      focusDist := focusD
    }
  }
  return b

/-- Scene 2 (`cornell`): Enclosed Cornell Box with Smooth Gold Knot, Sapphire Glass & Mirror Monolith. -/
def buildCornellScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}
  let (b1, matWhite)   := b.addMaterial (MaterialDesc.diffuse ⟨0.74, 0.74, 0.73⟩)
  b := b1
  let (b2, matRed)     := b.addMaterial (MaterialDesc.diffuse ⟨0.68, 0.07, 0.06⟩)
  b := b2
  let (b3, matGreen)   := b.addMaterial (MaterialDesc.diffuse ⟨0.11, 0.52, 0.14⟩)
  b := b3
  let (b4, matLight)   := b.addMaterial (MaterialDesc.light ⟨17.5, 15.2, 12.0⟩)
  b := b4
  let (b5, matMarble)  := b.addMaterial (MaterialDesc.marbleClearcoat ⟨0.18, 0.20, 0.25⟩ ⟨0.88, 0.89, 0.92⟩ 1.4 0.03)
  b := b5
  let (b6, matChrome)  := b.addMaterial (MaterialDesc.metal ⟨0.95, 0.96, 0.98⟩ 0.008)
  b := b6
  let (b7, matGold)    := b.addMaterial (MaterialDesc.metal ⟨1.0, 0.77, 0.33⟩ 0.05)
  b := b7
  let (b8, matGlass)   := b.addMaterial (MaterialDesc.glass 1.55 ⟨1.65, 0.55, 0.08⟩ ⟨0.98, 0.98, 1.0⟩ 0.0)
  b := b8
  let (b9, matDiamond) := b.addMaterial (MaterialDesc.dispersiveCrystal 2.417 0.075 ⟨0.02, 0.10, 0.22⟩)
  b := b9

  -- Room enclosure: X ∈ [-2.5, 2.5], Y ∈ [0, 5.0], Z ∈ [-2.5, 2.5]
  -- Floor, Ceiling, Back wall (`Z = -2.5`)
  b := b.addQuad ⟨-2.5, 0.0, 2.5⟩  ⟨2.5, 0.0, 2.5⟩   ⟨2.5, 0.0, -2.5⟩  ⟨-2.5, 0.0, -2.5⟩ matMarble
  b := b.addQuad ⟨-2.5, 5.0, -2.5⟩ ⟨2.5, 5.0, -2.5⟩  ⟨2.5, 5.0, 2.5⟩   ⟨-2.5, 5.0, 2.5⟩  matWhite
  b := b.addQuad ⟨-2.5, 0.0, -2.5⟩ ⟨2.5, 0.0, -2.5⟩  ⟨2.5, 5.0, -2.5⟩  ⟨-2.5, 5.0, -2.5⟩ matWhite
  -- Left wall (`X = -2.5`, Red) & Right wall (`X = +2.5`, Green)
  b := b.addQuad ⟨-2.5, 0.0, 2.5⟩  ⟨-2.5, 0.0, -2.5⟩ ⟨-2.5, 5.0, -2.5⟩ ⟨-2.5, 5.0, 2.5⟩  matRed
  b := b.addQuad ⟨2.5, 0.0, -2.5⟩  ⟨2.5, 0.0, 2.5⟩   ⟨2.5, 5.0, 2.5⟩   ⟨2.5, 5.0, -2.5⟩  matGreen

  -- Ceiling softbox area light (`1.7m × 1.5m`)
  b := b.addQuad ⟨-0.85, 4.985, -0.75⟩ ⟨0.85, 4.985, -0.75⟩ ⟨0.85, 4.985, 0.75⟩ ⟨-0.85, 4.985, 0.75⟩ matLight

  -- Tall rotated monolith + Chrome orb + Amber Beer-Lambert Glass sphere + Gold Torus Knot + Diamond
  b := b.addBox ⟨-0.92, 1.45, -0.82⟩ ⟨0.68, 1.45, 0.68⟩ 0.34 matWhite
  b := b.addTorusKnot ⟨-0.92, 3.48, -0.82⟩ 0.36 0.15 0.078 2 3 108 20 0.35 0.4 matGold

  b := b.addBox ⟨0.95, 0.65, 0.45⟩ ⟨0.65, 0.65, 0.65⟩ (-0.30) matWhite
  b := b.addSphere ⟨0.95, 2.02, 0.45⟩ 0.72 matGlass

  b := b.addSphere ⟨-1.15, 0.66, 0.95⟩ 0.66 matChrome
  b := b.addCrystalOctahedron ⟨0.12, 0.56, 1.42⟩ 0.42 1.30 0.52 matDiamond

  let lookAt : Vec3 := ⟨0.0, 2.38, -0.2⟩
  let camX := 1.4 * Float.sin (orbitRad * 0.25)
  let lookFrom : Vec3 := ⟨camX, 2.48, 6.75⟩

  b := { b with
    sky := { enabled := false, ambientBg := ⟨0.01, 0.01, 0.012⟩ }
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 39.0
      aperture  := 0.02
      focusDist := Vec3.len (lookFrom - ⟨0.0, 2.0, 0.4⟩)
    }
  }
  return b

/-- Scene 3 (`galaxy`): 10,200+ Primitive Spiral Vortex (SAH BVH High-Complexity Stress Test!). -/
def buildGalaxyScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}
  let (b1, matFloor)   := b.addMaterial (MaterialDesc.gridFloor ⟨0.05, 0.06, 0.09⟩ ⟨0.18, 0.45, 0.82⟩ 0.5 0.04)
  b := b1
  let (b2, matChrome)  := b.addMaterial (MaterialDesc.metal ⟨0.96, 0.97, 0.99⟩ 0.01)
  b := b2
  let (b3, matGold)    := b.addMaterial (MaterialDesc.metal ⟨1.0, 0.78, 0.34⟩ 0.06)
  b := b3
  let (b4, matCopper)  := b.addMaterial (MaterialDesc.metal ⟨0.95, 0.58, 0.42⟩ 0.08)
  b := b4
  let (b5, matRuby)    := b.addMaterial (MaterialDesc.glass 1.54 ⟨0.15, 2.2, 2.4⟩ Vec3.one 0.0)
  b := b5
  let (b6, matSapphire):= b.addMaterial (MaterialDesc.glass 1.58 ⟨2.3, 1.4, 0.12⟩ Vec3.one 0.0)
  b := b6
  let (b7, matCobalt)  := b.addMaterial (MaterialDesc.clearcoat ⟨0.10, 0.30, 0.88⟩ 0.03 1.5)
  b := b7
  let (b8, matPearl)   := b.addMaterial (MaterialDesc.clearcoat ⟨0.92, 0.93, 0.96⟩ 0.03 1.5)
  b := b8
  let (b9, matStarWarm):= b.addMaterial (MaterialDesc.light ⟨14.0, 10.5, 6.5⟩)
  b := b9
  let (b10, matStarCyan):= b.addMaterial (MaterialDesc.light ⟨6.0, 12.0, 18.0⟩)
  b := b10

  b := b.addQuad ⟨-45.0, 0.0, 45.0⟩ ⟨45.0, 0.0, 45.0⟩ ⟨45.0, 0.0, -45.0⟩ ⟨-45.0, 0.0, -45.0⟩ matFloor

  -- Central smooth (3, 5) Chrome Torus Knot (`5,760` smooth triangles!)
  b := b.addTorusKnot ⟨0.0, 2.25, 0.0⟩ 1.05 0.42 0.16 3 5 144 20 0.35 0.2 matChrome

  -- 7,850 golden-angle spiral spheres + crystal octahedra => >10,250 total BVH primitives!
  let goldenAngle := 2.39996322972865332
  let numSpiral : Nat := 7850
  for i in [0:numSpiral] do
    let fi := (i + 1).toFloat
    let tNorm := fi / numSpiral.toFloat
    let r := 1.45 + 14.5 * Float.sqrt tNorm
    let theta := fi * goldenAngle + 2.4 * Float.log (1.0 + r)
    let armWave := Float.sin (theta * 3.0 - r * 0.85)
    let px := r * Float.cos theta
    let pz := r * Float.sin theta
    let py := 0.22 + (1.85 * Float.exp (-r * 0.22)) * (0.55 + 0.45 * armWave) + 0.14 * Float.cos (fi * 0.37)
    let rad := 0.055 + 0.065 * (1.0 - 0.55 * tNorm) * (0.65 + 0.35 * Float.sin (fi * 1.7))
    let mSel := i % 25
    -- Keep NEE light table lean & potent (~40 beacon stars) while the rest are reflective/refractive!
    if i % 200 == 0 then
      b := b.addSphere ⟨px, py + 0.2, pz⟩ (rad * 1.65) (if (i / 200) % 2 == 0 then matStarWarm else matStarCyan)
    else if mSel == 0 then
      b := b.addCrystalOctahedron ⟨px, py, pz⟩ (rad * 1.25) 1.2 (fi * 0.3) matSapphire
    else if mSel < 5 then
      b := b.addSphere ⟨px, py, pz⟩ rad matGold
    else if mSel < 9 then
      b := b.addSphere ⟨px, py, pz⟩ rad matChrome
    else if mSel < 13 then
      b := b.addSphere ⟨px, py, pz⟩ rad matCopper
    else if mSel < 17 then
      b := b.addSphere ⟨px, py, pz⟩ rad matRuby
    else if mSel < 21 then
      b := b.addSphere ⟨px, py, pz⟩ rad matCobalt
    else
      b := b.addSphere ⟨px, py, pz⟩ rad matPearl

  -- Elevated key lights
  b := b.addSphere ⟨-5.0, 7.5, 5.5⟩ 1.25 matStarWarm
  b := b.addSphere ⟨5.5, 6.5, -4.5⟩ 1.15 matStarCyan

  let lookAt : Vec3 := ⟨0.0, 1.35, 0.0⟩
  let lookFrom := orbitLookFrom lookAt ⟨0.0, 5.2, 10.8⟩ orbitRad

  b := { b with
    sky := {
      enabled := true
      zenithColor  := ⟨0.02, 0.04, 0.12⟩
      horizonColor := ⟨0.12, 0.18, 0.32⟩
      groundColor  := ⟨0.02, 0.02, 0.04⟩
      sunDir       := Vec3.normalize ⟨-0.45, 0.55, -0.70⟩
      sunColor     := ⟨9.0, 7.5, 6.0⟩
      sunCosRadius := 0.9992
    }
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 38.0
      aperture  := 0.06
      focusDist := Vec3.len (lookFrom - ⟨0.0, 1.8, 0.0⟩)
    }
  }
  return b

/-- Scene 4 (`crystal`): Crystal Cathedral (Beer-Lambert Dielectric & TIR Study). -/
def buildCrystalScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}
  let (b1, matMarble)  := b.addMaterial (MaterialDesc.marbleClearcoat ⟨0.14, 0.17, 0.23⟩ ⟨0.92, 0.93, 0.95⟩ 1.4 0.025)
  b := b1
  let (b2, matDiamond) := b.addMaterial (MaterialDesc.dispersiveCrystal 2.417 0.085 ⟨0.01, 0.04, 0.08⟩)
  b := b2
  let (b3, matRuby)    := b.addMaterial (MaterialDesc.glass 1.56 ⟨0.10, 2.80, 2.95⟩ Vec3.one 0.0 0.03)
  b := b3
  let (b4, matAmber)   := b.addMaterial (MaterialDesc.glass 1.54 ⟨0.12, 0.95, 3.40⟩ Vec3.one 0.0 0.03)
  b := b4
  let (b5, matEmerald) := b.addMaterial (MaterialDesc.glass 1.58 ⟨2.75, 0.14, 2.05⟩ Vec3.one 0.0 0.04)
  b := b5
  let (b6, matSapphire):= b.addMaterial (MaterialDesc.glass 1.62 ⟨2.85, 1.60, 0.10⟩ Vec3.one 0.0 0.04)
  b := b6
  let (b7, matGold)    := b.addMaterial (MaterialDesc.thinFilmIridescent ⟨0.88, 0.78, 0.52⟩ 420.0 1.68 0.025 true)
  b := b7
  let (b8, matWarm)    := b.addMaterial (MaterialDesc.light ⟨16.0, 13.5, 10.2⟩)
  b := b8
  let (b9, matCool)    := b.addMaterial (MaterialDesc.light ⟨8.0, 13.0, 18.0⟩)
  b := b9

  b := b.addQuad ⟨-20.0, 0.0, 20.0⟩ ⟨20.0, 0.0, 20.0⟩ ⟨20.0, 0.0, -20.0⟩ ⟨-20.0, 0.0, -20.0⟩ matMarble

  -- Center giant faceted Diamond Icosahedron + Gold crown ring
  b := b.addIcosahedron ⟨0.0, 1.18, 0.0⟩ 1.05 0.35 matDiamond
  b := b.addTorusKnot ⟨0.0, 0.22, 0.0⟩ 1.35 0.12 0.07 3 2 120 20 0.0 0.2 matGold

  let gems := #[matRuby, matAmber, matEmerald, matSapphire]
  for i in [0:8] do
    let ang := twoPi * i.toFloat / 8.0 + 0.2
    let r := 2.75
    let px := r * Float.cos ang
    let pz := r * Float.sin ang
    let gm := gems[i % 4]!
    if i % 2 == 0 then
      b := b.addSphere ⟨px, 0.68, pz⟩ 0.68 gm
    else
      b := b.addCrystalOctahedron ⟨px, 0.82, pz⟩ 0.56 1.35 (ang + 0.4) gm

  b := b.addSphere ⟨-3.5, 4.5, 3.0⟩ 0.90 matWarm
  b := b.addSphere ⟨3.8, 4.2, -2.8⟩ 0.85 matCool

  let lookAt : Vec3 := ⟨0.0, 0.95, 0.0⟩
  let lookFrom := orbitLookFrom lookAt ⟨0.2, 2.2, 6.2⟩ orbitRad
  b := { b with
    sky := {
      enabled := true
      zenithColor  := ⟨0.08, 0.16, 0.38⟩
      horizonColor := ⟨0.55, 0.65, 0.82⟩
      groundColor  := ⟨0.06, 0.07, 0.09⟩
      sunDir       := Vec3.normalize ⟨0.5, 0.55, -0.66⟩
      sunColor     := ⟨12.0, 10.5, 8.8⟩
      sunCosRadius := 0.9992
    }
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 37.0
      aperture  := 0.045
      focusDist := Vec3.len (lookFrom - lookAt)
    }
  }
  return b

/-- Scene 5 (`rtiow`): Exact Peter Shirley *Ray Tracing in One Weekend* 488-Sphere Cover Scene!
    Used for direct apples-to-apples benchmarking against `kmill/lean4-raytracer` (500×333 @ 80 SPP, depth 30). -/
def buildRtiowScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}
  let (b1, matGround) := b.addMaterial (MaterialDesc.diffuse ⟨0.5, 0.5, 0.5⟩)
  b := b1
  b := b.addSphere ⟨0.0, -1000.0, 0.0⟩ 1000.0 matGround

  let (bGlass0, matGlassShared) := b.addMaterial (MaterialDesc.glass 1.5)
  b := bGlass0

  let mut rng : UInt64 := 0x20261218CAFEBEEF
  for ia in [0:22] do
    let af : Float := ia.toFloat - 11.0
    for ib in [0:22] do
      let bf : Float := ib.toFloat - 11.0
      let (chooseMat, r1) := rngFloat rng
      let (jx, r2) := rngFloat r1
      let (jz, r3) := rngFloat r2
      rng := r3
      let center : Vec3 := ⟨af + 0.9 * jx, 0.2, bf + 0.9 * jz⟩
      if Vec3.len (center - ⟨4.0, 0.2, 0.0⟩) > 0.9 then
        if chooseMat < 0.8 then
          let (c1, s1) := rngFloat rng
          let (c2, s2) := rngFloat s1
          let (c3, s3) := rngFloat s2
          let (c4, s4) := rngFloat s3
          let (c5, s5) := rngFloat s4
          let (c6, s6) := rngFloat s5
          rng := s6
          let alb : Vec3 := ⟨c1 * c2, c3 * c4, c5 * c6⟩
          let (bNext, mid) := b.addMaterial (MaterialDesc.diffuse alb)
          b := bNext.addSphere center 0.2 mid
        else if chooseMat < 0.95 then
          let (c1, s1) := rngFloat rng
          let (c2, s2) := rngFloat s1
          let (c3, s3) := rngFloat s2
          let (fz, s4) := rngFloat s3
          rng := s4
          let f0 : Vec3 := ⟨0.5 * (1.0 + c1), 0.5 * (1.0 + c2), 0.5 * (1.0 + c3)⟩
          let (bNext, mid) := b.addMaterial (MaterialDesc.metal f0 (0.5 * fz))
          b := bNext.addSphere center 0.2 mid
        else
          b := b.addSphere center 0.2 matGlassShared

  -- Three classic RTIOW hero spheres
  b := b.addSphere ⟨0.0, 1.0, 0.0⟩ 1.0 matGlassShared
  let (bDiff, matHeroDiff) := b.addMaterial (MaterialDesc.diffuse ⟨0.4, 0.2, 0.1⟩)
  b := bDiff.addSphere ⟨-4.0, 1.0, 0.0⟩ 1.0 matHeroDiff
  let (bMet, matHeroMet)   := b.addMaterial (MaterialDesc.metal ⟨0.7, 0.6, 0.5⟩ 0.0)
  b := bMet.addSphere ⟨4.0, 1.0, 0.0⟩ 1.0 matHeroMet

  let lookAt : Vec3 := ⟨0.0, 0.0, 0.0⟩
  let lookFrom := orbitLookFrom lookAt ⟨13.0, 2.0, 3.0⟩ orbitRad
  b := { b with
    sky := { enabled := true, classicRtiow := true }
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 20.0
      aperture  := 0.1
      focusDist := 10.0
    }
  }
  return b

/-- Scene 6 (`motion`): Kinetic Instanced Crystal Colonnade, Shutter Motion Blur & 2D-CDF Studio HDRI! -/
def buildMotionScene (orbitRad : Float := 0.0) : SceneBuilder := Id.run do
  let mut b : SceneBuilder := {}
  let (b1, matFloor)   := b.addMaterial (MaterialDesc.marbleClearcoat ⟨0.12, 0.14, 0.20⟩ ⟨0.88, 0.90, 0.94⟩ 1.3 0.025)
  b := b1
  let (b2, matGold)    := b.addMaterial (MaterialDesc.metal ⟨1.0, 0.78, 0.34⟩ 0.04)
  b := b2
  let (b3, matIrid)    := b.addMaterial (MaterialDesc.thinFilmIridescent ⟨0.80, 0.78, 0.86⟩ 420.0 1.68 0.03 true)
  b := b3
  let (b4, matRuby)    := b.addMaterial (MaterialDesc.glass 1.56 ⟨0.10, 2.50, 2.75⟩ Vec3.one 0.0 0.03)
  b := b4
  let (b5, matSapphire):= b.addMaterial (MaterialDesc.glass 1.64 ⟨2.45, 1.50, 0.10⟩ Vec3.one 0.0 0.045)
  b := b5
  let (b6, matDiamond) := b.addMaterial (MaterialDesc.dispersiveCrystal 2.417 0.075)
  b := b6
  let (b7, matStreakW) := b.addMaterial (MaterialDesc.light ⟨14.0, 9.5, 4.5⟩)
  b := b7
  let (b8, matStreakC) := b.addMaterial (MaterialDesc.light ⟨4.5, 11.5, 18.0⟩)
  b := b8

  b := b.addQuad ⟨-26.0, 0.0, 26.0⟩ ⟨26.0, 0.0, 26.0⟩ ⟨26.0, 0.0, -26.0⟩ ⟨-26.0, 0.0, -26.0⟩ matFloor

  -- Build a single prototype Smooth Knot + Crystal Finial `TriMesh` ONCE, then instance 10 times!
  let mut proto : SceneBuilder := {}
  proto := proto.addTorusKnot Vec3.zero 0.42 0.16 0.085 2 3 84 16 0.0 0.0 matGold
  proto := proto.addIcosahedron ⟨0.0, 0.78, 0.0⟩ 0.24 0.0 matDiamond
  let protoMesh : TriMesh := ⟨proto.triangles, AABB.empty⟩

  let instMats := #[matGold, matIrid, matSapphire, matDiamond, matRuby]
  for i in [0:10] do
    let ang := twoPi * i.toFloat / 10.0
    let r := 3.35
    let px := r * Float.cos ang
    let pz := r * Float.sin ang
    let xf : Transform3D := {
      scale     := ⟨0.88, 0.95 + 0.12 * Float.sin (i.toFloat * 1.3), 0.88⟩
      rotX      := 0.18 * Float.cos ang
      rotY      := -ang + halfPi
      rotZ      := 0.12 * Float.sin ang
      translate := ⟨px, 0.92, pz⟩
    }
    b := b.addMeshInstance protoMesh xf (some instMats[i % 5]!)

  -- Center Iridescent Thin-Film Hero Sphere
  b := b.addSphere ⟨0.0, 1.05, 0.0⟩ 1.02 matIrid

  -- Physical Shutter Motion-Blurred Streaking Orbs (`t ∈ [0, 1]` swept-AABB BVH!)
  b := b.addMovingSphere ⟨-1.85, 0.62, 1.65⟩ ⟨0.95, 0.22, -0.35⟩ 0.46 matRuby
  b := b.addMovingSphere ⟨1.35, 0.58, 1.75⟩  ⟨-0.88, 0.28, 0.25⟩ 0.44 matGold
  b := b.addMovingSphere ⟨-1.10, 1.95, 1.10⟩ ⟨1.25, -0.18, 0.40⟩ 0.22 matStreakW
  b := b.addMovingSphere ⟨1.20, 1.65, -0.90⟩ ⟨-1.35, 0.24, 0.45⟩ 0.20 matStreakC

  let lookAt : Vec3 := ⟨0.0, 1.05, 0.25⟩
  let lookFrom := orbitLookFrom lookAt ⟨0.15, 2.05, 6.35⟩ orbitRad
  let studioEnv := generateProceduralStudioHDR 256 128

  b := { b with
    envMap := studioEnv
    camera := {
      lookFrom  := lookFrom
      lookAt    := lookAt
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 38.0
      aperture  := 0.035
      focusDist := Vec3.len (lookFrom - lookAt)
    }
  }
  return b

def buildNamedScene (name : String) (orbitRad : Float := 0.0) : SceneBuilder :=
  match name.toLower with
  | "cornell"  => buildCornellScene orbitRad
  | "galaxy"   => buildGalaxyScene orbitRad
  | "crystal"  => buildCrystalScene orbitRad
  | "rtiow"    => buildRtiowScene orbitRad
  | "motion"   => buildMotionScene orbitRad
  | _          => buildShowcaseScene orbitRad

end TheMeanLeanRayTracingMachine
