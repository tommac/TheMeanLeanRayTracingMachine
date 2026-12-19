/-
  TheMeanLeanRayTracingMachine.Geometry
  Flat Structure-of-Arrays (SoA) geometry storage (Analytic Spheres + Smooth-Normal Triangles),
  procedural mesh generators (boxes, quads, faceted crystals, smooth tori & torus knots),
  thin-lens DOF camera, and exact solid-angle/area light sampling for MIS.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material

namespace TheMeanLeanRayTracingMachine

open FastArray

/-- Primitive tag encoding:
    - `0xFFFFFFFF`: ray miss
    - bit 31 == 0: analytic sphere index `primCode`
    - bit 31 == 1: triangle index `primCode &&& 0x7FFFFFFF` -/
@[always_inline] def missPrim : UInt32 := 0xFFFFFFFF
@[always_inline] def triTagBit : UInt32 := 0x80000000
@[always_inline] def primIndexMask : UInt32 := 0x7FFFFFFF

@[always_inline] def encodeSpherePrim (idx : UInt32) : UInt32 := idx
@[always_inline] def encodeTriPrim (idx : UInt32) : UInt32 := idx ||| triTagBit
@[always_inline] def isTriPrim (code : UInt32) : Bool := (code &&& triTagBit) != 0

/-! ## Environment / Sky Configuration & Thin-Lens Camera -/

structure SkyConfig where
  enabled      : Bool  := true
  classicRtiow : Bool  := false
  zenithColor  : Vec3  := ⟨0.14, 0.32, 0.78⟩
  horizonColor : Vec3  := ⟨0.75, 0.85, 0.98⟩
  groundColor  : Vec3  := ⟨0.08, 0.09, 0.11⟩
  sunDir       : Vec3  := Vec3.normalize ⟨0.58, 0.62, 0.52⟩
  sunColor     : Vec3  := ⟨14.0, 12.2, 9.8⟩
  sunCosRadius : Float := 0.99935
  ambientBg    : Vec3  := ⟨0.0, 0.0, 0.0⟩
  deriving Repr, Inhabited

structure CameraConfig where
  lookFrom  : Vec3  := ⟨0.0, 2.0, 6.0⟩
  lookAt    : Vec3  := ⟨0.0, 1.0, 0.0⟩
  vup       : Vec3  := ⟨0.0, 1.0, 0.0⟩
  vfovDeg   : Float := 38.0
  aperture  : Float := 0.04
  focusDist : Float := 6.0
  deriving Repr, Inhabited

/-- Flat scalar Camera (zero nested `lean_object*` pointers -> zero refcount traffic!). -/
structure Camera where
  ox : Float
  oy : Float
  oz : Float
  llx : Float
  lly : Float
  llz : Float
  hx : Float
  hy : Float
  hz : Float
  vx : Float
  vy : Float
  vz : Float
  ux : Float
  uy : Float
  uz : Float
  vvx : Float
  vvy : Float
  vvz : Float
  lensRadius : Float
  deriving Repr, Inhabited

structure CameraRay where
  ox  : Float
  oy  : Float
  oz  : Float
  dx  : Float
  dy  : Float
  dz  : Float
  rng : UInt64
  deriving Inhabited

def Camera.fromConfig (cfg : CameraConfig) (aspect : Float) : Camera :=
  let theta := cfg.vfovDeg * (pi / 180.0)
  let h := Float.tan (theta * 0.5)
  let viewportHeight := 2.0 * h
  let viewportWidth := aspect * viewportHeight
  let w := Vec3.normalize (cfg.lookFrom - cfg.lookAt)
  let u := Vec3.normalize (Vec3.cross cfg.vup w)
  let v := Vec3.cross w u
  let horiz := u * (cfg.focusDist * viewportWidth)
  let vert := v * (cfg.focusDist * viewportHeight)
  let llc := cfg.lookFrom - horiz * 0.5 - vert * 0.5 - w * cfg.focusDist
  { ox := cfg.lookFrom.x, oy := cfg.lookFrom.y, oz := cfg.lookFrom.z
    llx := llc.x, lly := llc.y, llz := llc.z
    hx := horiz.x, hy := horiz.y, hz := horiz.z
    vx := vert.x, vy := vert.y, vz := vert.z
    ux := u.x, uy := u.y, uz := u.z
    vvx := v.x, vvy := v.y, vvz := v.z
    lensRadius := cfg.aperture * 0.5 }

@[always_inline] def Camera.generateRay (cam : @& Camera) (s t : Float) (rng : UInt64) : CameraRay :=
  if cam.lensRadius > 1.0e-6 then
    let (rdx, rdy, rng') := sampleUnitDisk rng
    let lr := cam.lensRadius
    let offX := cam.ux * (lr * rdx) + cam.vvx * (lr * rdy)
    let offY := cam.uy * (lr * rdx) + cam.vvy * (lr * rdy)
    let offZ := cam.uz * (lr * rdx) + cam.vvz * (lr * rdy)
    let ox := cam.ox + offX
    let oy := cam.oy + offY
    let oz := cam.oz + offZ
    let tx := cam.llx + cam.hx * s + cam.vx * t - ox
    let ty := cam.lly + cam.hy * s + cam.vy * t - oy
    let tz := cam.llz + cam.hz * s + cam.vz * t - oz
    let d := Vec3.normalize ⟨tx, ty, tz⟩
    ⟨ox, oy, oz, d.x, d.y, d.z, rng'⟩
  else
    let tx := cam.llx + cam.hx * s + cam.vx * t - cam.ox
    let ty := cam.lly + cam.hy * s + cam.vy * t - cam.oy
    let tz := cam.llz + cam.hz * s + cam.vz * t - cam.oz
    let d := Vec3.normalize ⟨tx, ty, tz⟩
    ⟨cam.ox, cam.oy, cam.oz, d.x, d.y, d.z, rng⟩

/-! ## High-Level Scene Builder -/

structure SphereSpec where
  center : Vec3
  radius : Float
  matId  : UInt32
  deriving Repr, Inhabited

structure TriSpec where
  v0    : Vec3
  v1    : Vec3
  v2    : Vec3
  n0    : Vec3
  n1    : Vec3
  n2    : Vec3
  matId : UInt32
  deriving Repr, Inhabited

structure SceneBuilder where
  materials : Array MaterialDesc := #[]
  spheres   : Array SphereSpec   := #[]
  triangles : Array TriSpec      := #[]
  sky       : SkyConfig          := {}
  camera    : CameraConfig       := {}
  deriving Repr, Inhabited

namespace SceneBuilder

def addMaterial (b : SceneBuilder) (m : MaterialDesc) : SceneBuilder × UInt32 :=
  let id := UInt32.ofNat b.materials.size
  ({ b with materials := b.materials.push m }, id)

def addSphere (b : SceneBuilder) (center : Vec3) (radius : Float) (matId : UInt32) : SceneBuilder :=
  { b with spheres := b.spheres.push ⟨center, radius, matId⟩ }

def addSmoothTriangle (b : SceneBuilder) (v0 v1 v2 n0 n1 n2 : Vec3) (matId : UInt32) : SceneBuilder :=
  { b with triangles := b.triangles.push ⟨v0, v1, v2, Vec3.normalize n0, Vec3.normalize n1, Vec3.normalize n2, matId⟩ }

def addTriangle (b : SceneBuilder) (v0 v1 v2 : Vec3) (matId : UInt32) : SceneBuilder :=
  let fn := Vec3.normalize (Vec3.cross (v1 - v0) (v2 - v0))
  { b with triangles := b.triangles.push ⟨v0, v1, v2, fn, fn, fn, matId⟩ }

/-- Counter-clockwise quad `v0 -> v1 -> v2 -> v3` split into two triangles. -/
def addQuad (b : SceneBuilder) (v0 v1 v2 v3 : Vec3) (matId : UInt32) : SceneBuilder :=
  let b := b.addTriangle v0 v1 v2 matId
  b.addTriangle v0 v2 v3 matId

@[always_inline] def rotYVec (p : Vec3) (cosA sinA : Float) : Vec3 :=
  ⟨cosA * p.x + sinA * p.z, p.y, -sinA * p.x + cosA * p.z⟩

/-- Oriented 3D box centered at `center` with `halfExtents` and Y-axis rotation `rotYRad`. -/
def addBox (b : SceneBuilder) (center halfExtents : Vec3) (rotYRad : Float) (matId : UInt32) : SceneBuilder :=
  let c := Float.cos rotYRad
  let s := Float.sin rotYRad
  let hx := halfExtents.x
  let hy := halfExtents.y
  let hz := halfExtents.z
  let pt := fun (x y z : Float) => center + rotYVec ⟨x, y, z⟩ c s
  let p000 := pt (-hx) (-hy) (-hz)
  let p100 := pt hx (-hy) (-hz)
  let p110 := pt hx hy (-hz)
  let p010 := pt (-hx) hy (-hz)
  let p001 := pt (-hx) (-hy) hz
  let p101 := pt hx (-hy) hz
  let p111 := pt hx hy hz
  let p011 := pt (-hx) hy hz
  let b := b.addQuad p001 p101 p111 p011 matId -- +Z front
  let b := b.addQuad p100 p000 p010 p110 matId -- -Z back
  let b := b.addQuad p101 p100 p110 p111 matId -- +X right
  let b := b.addQuad p000 p001 p011 p010 matId -- -X left
  let b := b.addQuad p011 p111 p110 p010 matId -- +Y top
  b.addQuad p000 p100 p101 p001 matId          -- -Y bottom

/-- Faceted crystal octahedron (8 faces) with vertical elongation `yStretch`. -/
def addCrystalOctahedron (b : SceneBuilder) (center : Vec3) (radius yStretch rotYRad : Float)
    (matId : UInt32) : SceneBuilder :=
  let c := Float.cos rotYRad
  let s := Float.sin rotYRad
  let top := center + ⟨0.0, radius * yStretch, 0.0⟩
  let bot := center - ⟨0.0, radius * yStretch, 0.0⟩
  let e0 := center + rotYVec ⟨radius, 0.0, 0.0⟩ c s
  let e1 := center + rotYVec ⟨0.0, 0.0, -radius⟩ c s
  let e2 := center + rotYVec ⟨-radius, 0.0, 0.0⟩ c s
  let e3 := center + rotYVec ⟨0.0, 0.0, radius⟩ c s
  let b := b.addTriangle top e3 e0 matId
  let b := b.addTriangle top e0 e1 matId
  let b := b.addTriangle top e1 e2 matId
  let b := b.addTriangle top e2 e3 matId
  let b := b.addTriangle bot e0 e3 matId
  let b := b.addTriangle bot e1 e0 matId
  let b := b.addTriangle bot e2 e1 matId
  b.addTriangle bot e3 e2 matId

/-- Faceted regular icosahedron (20 crystal faces). -/
def addIcosahedron (b : SceneBuilder) (center : Vec3) (radius rotYRad : Float) (matId : UInt32) : SceneBuilder :=
  let phi := 1.618033988749895
  let invLen := 1.0 / Float.sqrt (1.0 + phi * phi)
  let a := radius * invLen
  let g := radius * phi * invLen
  let c := Float.cos rotYRad
  let s := Float.sin rotYRad
  let mkV := fun (x y z : Float) => center + rotYVec ⟨x, y, z⟩ c s
  let verts : Array Vec3 := #[
    mkV (-a) g 0.0, mkV a g 0.0, mkV (-a) (-g) 0.0, mkV a (-g) 0.0,
    mkV 0.0 (-a) g, mkV 0.0 a g, mkV 0.0 (-a) (-g), mkV 0.0 a (-g),
    mkV g 0.0 (-a), mkV g 0.0 a, mkV (-g) 0.0 (-a), mkV (-g) 0.0 a
  ]
  let faces : Array (Nat × Nat × Nat) := #[
    (0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11),
    (1, 5, 9), (5, 11, 4), (11, 10, 2), (10, 7, 6), (7, 1, 8),
    (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8), (3, 8, 9),
    (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)
  ]
  faces.foldl (fun acc (i0, i1, i2) =>
    acc.addTriangle (verts[i0]!) (verts[i1]!) (verts[i2]!) matId) b

/-- Smooth-shaded `(p, q)` Torus Knot mesh with closed twist-free meridian framing! -/
def addTorusKnot (b : SceneBuilder) (center : Vec3)
    (majorR coilR tubeR : Float) (pKnot qKnot uSegs vSegs : Nat)
    (tiltX rotY : Float) (matId : UInt32) : SceneBuilder := Id.run do
  let cx := Float.cos tiltX
  let sx := Float.sin tiltX
  let cy := Float.cos rotY
  let sy := Float.sin rotY
  let xform := fun (v : Vec3) =>
    -- Tilt around X, then rotate around Y
    let vx := v.x
    let vy := cx * v.y - sx * v.z
    let vz := sx * v.y + cx * v.z
    ⟨cy * vx + sy * vz, vy, -sy * vx + cy * vz⟩
  let pf := pKnot.toFloat
  let qf := qKnot.toFloat
  let curvePt := fun (t : Float) =>
    let r := majorR + coilR * Float.cos (qf * t)
    ⟨r * Float.cos (pf * t), coilR * Float.sin (qf * t), r * Float.sin (pf * t)⟩
  let corePt := fun (t : Float) =>
    ⟨majorR * Float.cos (pf * t), 0.0, majorR * Float.sin (pf * t)⟩
  let mut ringPos : Array Vec3 := Array.mkEmpty (uSegs * vSegs)
  let mut ringNrm : Array Vec3 := Array.mkEmpty (uSegs * vSegs)
  let dt := 1.0e-4
  for iu in [0:uSegs] do
    let t := twoPi * iu.toFloat / uSegs.toFloat
    let c0 := curvePt t
    let tang := Vec3.normalize (curvePt (t + dt) - curvePt (t - dt))
    let radial := c0 - corePt t
    let binorm := Vec3.normalize (Vec3.cross tang radial)
    let norm := Vec3.normalize (Vec3.cross binorm tang)
    for iv in [0:vSegs] do
      let phi := twoPi * iv.toFloat / vSegs.toFloat
      let ln := norm * (Float.cos phi) + binorm * (Float.sin phi)
      let worldN := Vec3.normalize (xform ln)
      let worldP := center + xform (c0 + ln * tubeR)
      ringPos := ringPos.push worldP
      ringNrm := ringNrm.push worldN
  let mut out := b
  for iu in [0:uSegs] do
    let iuNext := (iu + 1) % uSegs
    for iv in [0:vSegs] do
      let ivNext := (iv + 1) % vSegs
      let i00 := iu * vSegs + iv
      let i10 := iuNext * vSegs + iv
      let i11 := iuNext * vSegs + ivNext
      let i01 := iu * vSegs + ivNext
      let p00 := ringPos[i00]!
      let p10 := ringPos[i10]!
      let p11 := ringPos[i11]!
      let p01 := ringPos[i01]!
      let n00 := ringNrm[i00]!
      let n10 := ringNrm[i10]!
      let n11 := ringNrm[i11]!
      let n01 := ringNrm[i01]!
      out := out.addSmoothTriangle p00 p10 p11 n00 n10 n11 matId
      out := out.addSmoothTriangle p00 p11 p01 n00 n11 n01 matId
  return out

end SceneBuilder

/-! ## Compiled Flat Cache-Line-Friendly Scene & BVH Storage -/

structure SceneData where
  -- Materials: `12 Floats` per material + packed `(texCode <<< 8) ||| matKind` UInt32
  matParams      : FloatArray
  matCodes       : Array UInt32
  -- Spheres: `4 Floats` (`cx, cy, cz, r`) per sphere
  sphereGeom     : FloatArray
  sphereMat      : Array UInt32
  numSpheres     : Nat
  -- Triangles: `9 Floats` (`v0, e1, e2`) in `triGeom`, `9 Floats` (`n0, n1, n2`) in `triNorm`
  triGeom        : FloatArray
  triNorm        : FloatArray
  triMat         : Array UInt32
  numTriangles   : Nat
  -- Emissive primitive codes for Next-Event Estimation + Veach MIS
  lightPrimCodes : Array UInt32
  -- Reordered primitive codes referenced by BVH leaves (`first .. first + count - 1`)
  bvhPrims       : Array UInt32
  -- Aila-Laine Dual-AABB BVH nodes:
  -- `bvhBounds`: 12 Floats per interior node (`lMinX..lMaxZ, rMinX..rMaxZ`)
  -- `bvhMeta`: 2 UInt32s per interior node (`leftMeta, rightMeta`)
  -- Leaf meta encoding: bit 31 set (`0x80000000`), `count = (meta >>> 24) &&& 0x7F`, `first = meta &&& 0x00FFFFFF`
  bvhBounds      : FloatArray
  bvhMeta        : Array UInt32
  rootMeta       : UInt32
  rootBounds     : AABB
  numBvhNodes    : Nat
  bvhMaxDepth    : Nat
  bvhSahCost     : Float
  -- Sky & Camera
  sky            : SkyConfig
  cameraCfg      : CameraConfig
  deriving Inhabited

/-! ## Zero-Allocation Hot-Loop Primitive Intersection & Deferred Hit Shading -/

/-- Fast analytic ray-sphere intersection returning `t` if `t ∈ (tMin, tMax)`, else `rayInf`.
    Uses a single formally proved block bounds check for all 4 consecutive Floats! -/
@[always_inline] def intersectSphereT (sphereGeom : @& FloatArray) (sphereIdx : USize)
    (ox oy oz dx dy dz tMin tMax : Float) : Float :=
  let base := sphereIdx * 4
  let sz := sphereGeom.usize
  if h : (4 : USize) ≤ sz ∧ base ≤ sz - (4 : USize) then
    let cx := sphereGeom.uget (base + 0) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let cy := sphereGeom.uget (base + 1) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let cz := sphereGeom.uget (base + 2) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let r  := sphereGeom.uget (base + 3) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let ocx := ox - cx
    let ocy := oy - cy
    let ocz := oz - cz
    let halfB := ocx * dx + ocy * dy + ocz * dz
    let c := ocx * ocx + ocy * ocy + ocz * ocz - r * r
    let disc := halfB * halfB - c
    if disc < 0.0 then
      rayInf
    else
      let sqrtd := Float.sqrt disc
      let t1 := -halfB - sqrtd
      if t1 > tMin && t1 < tMax then
        t1
      else
        let t2 := -halfB + sqrtd
        if t2 > tMin && t2 < tMax then t2 else rayInf
  else
    rayInf

/-- Fast Möller–Trumbore ray-triangle intersection returning `t` if `t ∈ (tMin, tMax)`, else `rayInf`.
    Uses a single formally proved block bounds check for all 9 consecutive Floats! -/
@[always_inline] def intersectTriT (triGeom : @& FloatArray) (triIdx : USize)
    (ox oy oz dx dy dz tMin tMax : Float) : Float :=
  let base := triIdx * 9
  let sz := triGeom.usize
  if h : (9 : USize) ≤ sz ∧ base ≤ sz - (9 : USize) then
    let v0x := triGeom.uget (base + 0) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let v0y := triGeom.uget (base + 1) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let v0z := triGeom.uget (base + 2) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e1x := triGeom.uget (base + 3) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e1y := triGeom.uget (base + 4) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e1z := triGeom.uget (base + 5) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e2x := triGeom.uget (base + 6) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e2y := triGeom.uget (base + 7) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    let e2z := triGeom.uget (base + 8) (usize_offset_in_bounds rfl h.1 h.2 (usize_lit_lt (by decide) (by decide)))
    -- pvec = d × e2
    let px := dy * e2z - dz * e2y
    let py := dz * e2x - dx * e2z
    let pz := dx * e2y - dy * e2x
    let det := e1x * px + e1y * py + e1z * pz
    if Float.abs det < 1.0e-12 then
      rayInf
    else
      let invDet := 1.0 / det
      let tx := ox - v0x
      let ty := oy - v0y
      let tz := oz - v0z
      let u := (tx * px + ty * py + tz * pz) * invDet
      if u < 0.0 || u > 1.0 then
        rayInf
      else
        -- qvec = tvec × e1
        let qx := ty * e1z - tz * e1y
        let qy := tz * e1x - tx * e1z
        let qz := tx * e1y - ty * e1x
        let v := (dx * qx + dy * qy + dz * qz) * invDet
        if v < 0.0 || u + v > 1.0 then
          rayInf
        else
          let t := (e2x * qx + e2y * qy + e2z * qz) * invDet
          if t > tMin && t < tMax then t else rayInf
  else
    rayInf

@[always_inline] def intersectPrimT (sphereGeom triGeom : @& FloatArray) (primCode : UInt32)
    (ox oy oz dx dy dz tMin tMax : Float) : Float :=
  if isTriPrim primCode then
    intersectTriT triGeom (primCode &&& primIndexMask).toUSize ox oy oz dx dy dz tMin tMax
  else
    intersectSphereT sphereGeom primCode.toUSize ox oy oz dx dy dz tMin tMax

/-- Flat scalar HitInfo (zero nested `Vec3` heap pointers!). -/
structure HitInfo where
  t         : Float
  px        : Float
  py        : Float
  pz        : Float
  gnx       : Float
  gny       : Float
  gnz       : Float
  snx       : Float
  sny       : Float
  snz       : Float
  frontFace : Bool
  matId     : UInt32
  deriving Inhabited

@[always_inline] def HitInfo.p (h : HitInfo) : Vec3 := ⟨h.px, h.py, h.pz⟩
@[always_inline] def HitInfo.geomN (h : HitInfo) : Vec3 := ⟨h.gnx, h.gny, h.gnz⟩
@[always_inline] def HitInfo.shadeN (h : HitInfo) : Vec3 := ⟨h.snx, h.sny, h.snz⟩

/-- Reconstruct full shading attributes ONLY ONCE for the single winning primitive `primCode`. -/
@[inline] def computeWinningHit (scene : @& SceneData) (primCode : UInt32)
    (ro rd : Vec3) : HitInfo :=
  if isTriPrim primCode then
    let idx := (primCode &&& primIndexMask).toUSize
    let base := idx * 9
    let v0x := fget scene.triGeom (base + 0)
    let v0y := fget scene.triGeom (base + 1)
    let v0z := fget scene.triGeom (base + 2)
    let e1x := fget scene.triGeom (base + 3)
    let e1y := fget scene.triGeom (base + 4)
    let e1z := fget scene.triGeom (base + 5)
    let e2x := fget scene.triGeom (base + 6)
    let e2y := fget scene.triGeom (base + 7)
    let e2z := fget scene.triGeom (base + 8)
    let e1 : Vec3 := ⟨e1x, e1y, e1z⟩
    let e2 : Vec3 := ⟨e2x, e2y, e2z⟩
    let pvec := Vec3.cross rd e2
    let det := Vec3.dot e1 pvec
    let invDet := if Float.abs det > 1.0e-18 then 1.0 / det else 0.0
    let tvec : Vec3 := ⟨ro.x - v0x, ro.y - v0y, ro.z - v0z⟩
    let u := fclamp01 (Vec3.dot tvec pvec * invDet)
    let qvec := Vec3.cross tvec e1
    let v := fclamp01 (Vec3.dot rd qvec * invDet)
    let t := fmax rayEps (Vec3.dot e2 qvec * invDet)
    let p := Vec3.madd ro rd t
    let rawGeomN := Vec3.normalize (Vec3.cross e1 e2)
    let front := Vec3.dot rd rawGeomN < 0.0
    let geomN := if front then rawGeomN else -rawGeomN
    let n0 : Vec3 := ⟨fget scene.triNorm (base + 0), fget scene.triNorm (base + 1), fget scene.triNorm (base + 2)⟩
    let n1 : Vec3 := ⟨fget scene.triNorm (base + 3), fget scene.triNorm (base + 4), fget scene.triNorm (base + 5)⟩
    let n2 : Vec3 := ⟨fget scene.triNorm (base + 6), fget scene.triNorm (base + 7), fget scene.triNorm (base + 8)⟩
    let w := fmax 0.0 (1.0 - u - v)
    let interpN := Vec3.normalize (n0 * w + n1 * u + n2 * v)
    let orientedShadeN := if Vec3.dot interpN geomN >= 0.0 then interpN else -interpN
    let shadeN := if Vec3.dot orientedShadeN geomN > 0.02 then orientedShadeN else geomN
    let matId := u32get scene.triMat idx
    ⟨t, p.x, p.y, p.z, geomN.x, geomN.y, geomN.z, shadeN.x, shadeN.y, shadeN.z, front, matId⟩
  else
    let idx := primCode.toUSize
    let base := idx * 4
    let cx := fget scene.sphereGeom (base + 0)
    let cy := fget scene.sphereGeom (base + 1)
    let cz := fget scene.sphereGeom (base + 2)
    let r  := fget scene.sphereGeom (base + 3)
    let t := intersectSphereT scene.sphereGeom idx ro.x ro.y ro.z rd.x rd.y rd.z rayEps rayInf
    let p := Vec3.madd ro rd t
    let invR := if Float.abs r > 1.0e-12 then 1.0 / r else 1.0
    let outward : Vec3 := ⟨(p.x - cx) * invR, (p.y - cy) * invR, (p.z - cz) * invR⟩
    let front := Vec3.dot rd outward < 0.0
    let n := if front then outward else -outward
    let matId := u32get scene.sphereMat idx
    ⟨t, p.x, p.y, p.z, n.x, n.y, n.z, n.x, n.y, n.z, front, matId⟩

/-! ## Exact Solid-Angle & Area Light Sampling for Next-Event Estimation + MIS -/

/-- Flat scalar LightSample (embeds `rngOut : UInt64` directly -> zero `Prod`/`Vec3` heap boxes!). -/
structure LightSample where
  wix      : Float
  wiy      : Float
  wiz      : Float
  dist     : Float
  pdfOmega : Float
  emR      : Float
  emG      : Float
  emB      : Float
  rngOut   : UInt64
  deriving Inhabited

@[always_inline] def LightSample.wi (ls : LightSample) : Vec3 := ⟨ls.wix, ls.wiy, ls.wiz⟩
@[always_inline] def LightSample.emission (ls : LightSample) : Vec3 := ⟨ls.emR, ls.emG, ls.emB⟩

@[always_inline] def getMaterialEmission (scene : @& SceneData) (matId : UInt32) : Vec3 :=
  let mbase := matId.toUSize * 12
  ⟨fget scene.matParams (mbase + 9),
   fget scene.matParams (mbase + 10),
   fget scene.matParams (mbase + 11)⟩

/-- Analytical solid-angle PDF `p_light(wi)` when ray `(ro, rd)` hits emissive primitive `primCode`
    at hit point `hp` with geometric normal `geomN` and hit distance `hitT`. -/
def evalLightPdf (scene : @& SceneData) (primCode : UInt32)
    (ro rd hp geomN : Vec3) (hitT : Float) : Float :=
  let nLights := scene.lightPrimCodes.usize
  if nLights == 0 then
    0.0
  else
    let pSelect := 1.0 / nLights.toUInt64.toFloat
    if isTriPrim primCode then
      let idx := (primCode &&& primIndexMask).toUSize
      let base := idx * 9
      let e1 : Vec3 := ⟨fget scene.triGeom (base + 3), fget scene.triGeom (base + 4), fget scene.triGeom (base + 5)⟩
      let e2 : Vec3 := ⟨fget scene.triGeom (base + 6), fget scene.triGeom (base + 7), fget scene.triGeom (base + 8)⟩
      let area := 0.5 * Vec3.len (Vec3.cross e1 e2)
      let cosLight := Float.abs (Vec3.dot geomN rd)
      if area * cosLight > 1.0e-12 then
        pSelect * (hitT * hitT) / (area * cosLight)
      else
        0.0
    else
      let idx := primCode.toUSize
      let base := idx * 4
      let c : Vec3 := ⟨fget scene.sphereGeom (base + 0), fget scene.sphereGeom (base + 1), fget scene.sphereGeom (base + 2)⟩
      let r := fget scene.sphereGeom (base + 3)
      let distSq := Vec3.lenSq (c - ro)
      let rSq := r * r
      if distSq <= rSq * 1.0002 then
        -- Shading point inside/on sphere fallback: area measure
        let area := 4.0 * pi * rSq
        let cosLight := Float.abs (Vec3.dot geomN rd)
        if area * cosLight > 1.0e-12 then pSelect * (hitT * hitT) / (area * cosLight) else 0.0
      else
        let sinThetaMaxSq := rSq / distSq
        let cosThetaMax := Float.sqrt (fmax 0.0 (1.0 - sinThetaMaxSq))
        let solidAngle := twoPi * fmax 1.0e-10 (1.0 - cosThetaMax)
        let _ := hp
        pSelect / solidAngle

/-- Sample a direct light direction from shading point `p` with random state `rng`. -/
@[inline] def sampleDirectLight (scene : @& SceneData) (p : Vec3) (rng : UInt64) : LightSample :=
  let nLights := scene.lightPrimCodes.usize
  if nLights == 0 then
    ⟨0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, rng⟩
  else
    let (uSel, rng1) := rngFloat rng
    let (u1, rng2) := rngFloat rng1
    let (u2, rng3) := rngFloat rng2
    let nLightsF := nLights.toUInt64.toFloat
    let rawIdx := (uSel * nLightsF).toUInt64.toUSize
    let lIdx := if rawIdx >= nLights then nLights - 1 else rawIdx
    let primCode := u32get scene.lightPrimCodes lIdx
    let pSelect := 1.0 / nLightsF
    if isTriPrim primCode then
      let idx := (primCode &&& primIndexMask).toUSize
      let base := idx * 9
      let v0 : Vec3 := ⟨fget scene.triGeom (base + 0), fget scene.triGeom (base + 1), fget scene.triGeom (base + 2)⟩
      let e1 : Vec3 := ⟨fget scene.triGeom (base + 3), fget scene.triGeom (base + 4), fget scene.triGeom (base + 5)⟩
      let e2 : Vec3 := ⟨fget scene.triGeom (base + 6), fget scene.triGeom (base + 7), fget scene.triGeom (base + 8)⟩
      let su := Float.sqrt u1
      let b1 := 1.0 - su
      let b2 := u2 * su
      let lp := v0 + e1 * b1 + e2 * b2
      let toL := lp - p
      let distSq := Vec3.lenSq toL
      let dist := Float.sqrt distSq
      if dist < 1.0e-6 then
        ⟨0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, rng3⟩
      else
        let wi := toL * (1.0 / dist)
        let crossE := Vec3.cross e1 e2
        let crossLen := Vec3.len crossE
        let area := 0.5 * crossLen
        let ln := if crossLen > 1.0e-12 then crossE * (1.0 / crossLen) else ⟨0.0, 1.0, 0.0⟩
        let cosLight := Float.abs (Vec3.dot ln wi)
        if area * cosLight <= 1.0e-10 then
          ⟨0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, rng3⟩
        else
          let pdf := pSelect * distSq / (area * cosLight)
          let matId := u32get scene.triMat idx
          let emit := getMaterialEmission scene matId
          ⟨wi.x, wi.y, wi.z, dist, pdf, emit.x, emit.y, emit.z, rng3⟩
    else
      let idx := primCode.toUSize
      let base := idx * 4
      let c : Vec3 := ⟨fget scene.sphereGeom (base + 0), fget scene.sphereGeom (base + 1), fget scene.sphereGeom (base + 2)⟩
      let r := fget scene.sphereGeom (base + 3)
      let toC := c - p
      let distSq := Vec3.lenSq toC
      let rSq := r * r
      let matId := u32get scene.sphereMat idx
      let emit := getMaterialEmission scene matId
      if distSq <= rSq * 1.0002 then
        ⟨0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, rng3⟩
      else
        let dc := Float.sqrt distSq
        let wc := toC * (1.0 / dc)
        let sinThetaMaxSq := rSq / distSq
        let cosThetaMax := Float.sqrt (fmax 0.0 (1.0 - sinThetaMaxSq))
        let cosTheta := (1.0 - u1) + u1 * cosThetaMax
        let sinTheta := Float.sqrt (fmax 0.0 (1.0 - cosTheta * cosTheta))
        let phi := twoPi * u2
        let wi := localToWorld (sinTheta * Float.cos phi) (sinTheta * Float.sin phi) cosTheta wc
        let tHit := intersectSphereT scene.sphereGeom idx p.x p.y p.z wi.x wi.y wi.z rayEps rayInf
        let dist := if tHit < rayInf * 0.5 then tHit else (dc - r * cosTheta)
        let solidAngle := twoPi * fmax 1.0e-10 (1.0 - cosThetaMax)
        let pdf := pSelect / solidAngle
        ⟨wi.x, wi.y, wi.z, dist, pdf, emit.x, emit.y, emit.z, rng3⟩

end TheMeanLeanRayTracingMachine
