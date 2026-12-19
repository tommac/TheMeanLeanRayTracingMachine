/-
  TheMeanLeanRayTracingMachine.Math
  Unboxed/inlined 3D vector algebra, Duff-Pixar singularity-free orthonormal basis,
  axis-aligned bounding boxes, and SplitMix64 + R2 quasi-Monte Carlo sampling.
-/
import TheMeanLeanRayTracingMachine.FloatLit

namespace TheMeanLeanRayTracingMachine

@[always_inline] def pi : Float := 3.14159265358979323846
@[always_inline] def twoPi : Float := 6.28318530717958647692
@[always_inline] def halfPi : Float := 1.57079632679489661923
@[always_inline] def invPi : Float := 0.31830988618379067154
@[always_inline] def invTwoPi : Float := 0.15915494309189533577
@[always_inline] def rayEps : Float := 1.0e-4
@[always_inline] def rayInf : Float := 1.0e30

@[always_inline] def fmin (a b : Float) : Float := if a <= b then a else b
@[always_inline] def fmax (a b : Float) : Float := if a >= b then a else b
@[always_inline] def fclamp (x lo hi : Float) : Float := fmin (fmax x lo) hi
@[always_inline] def fclamp01 (x : Float) : Float := fmin (fmax x 0.0) 1.0
@[always_inline] def flerp (a b t : Float) : Float := a + (b - a) * t
@[always_inline] def fsqr (x : Float) : Float := x * x

/-- Safe reciprocal avoiding `0.0 * Inf = NaN` in IEEE-754 AABB slab tests. -/
@[always_inline] def safeInv (d : Float) : Float :=
  if Float.abs d < 1.0e-18 then
    if d >= 0.0 then 1.0e18 else -1.0e18
  else
    1.0 / d

structure Vec3 where
  x : Float
  y : Float
  z : Float
  deriving Repr, Inhabited, BEq

namespace Vec3

@[always_inline] def zero : Vec3 := ⟨0.0, 0.0, 0.0⟩
@[always_inline] def one : Vec3 := ⟨1.0, 1.0, 1.0⟩
@[always_inline] def splat (v : Float) : Vec3 := ⟨v, v, v⟩

@[always_inline] def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[always_inline] def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
@[always_inline] def mul (a b : Vec3) : Vec3 := ⟨a.x * b.x, a.y * b.y, a.z * b.z⟩
@[always_inline] def scale (a : Vec3) (s : Float) : Vec3 := ⟨a.x * s, a.y * s, a.z * s⟩
@[always_inline] def neg (a : Vec3) : Vec3 := ⟨-a.x, -a.y, -a.z⟩
@[always_inline] def madd (a b : Vec3) (s : Float) : Vec3 :=
  ⟨a.x + b.x * s, a.y + b.y * s, a.z + b.z * s⟩

@[always_inline] def dot (a b : Vec3) : Float := a.x * b.x + a.y * b.y + a.z * b.z

@[always_inline] def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y,
   a.z * b.x - a.x * b.z,
   a.x * b.y - a.y * b.x⟩

@[always_inline] def lenSq (a : Vec3) : Float := a.x * a.x + a.y * a.y + a.z * a.z
@[always_inline] def len (a : Vec3) : Float := Float.sqrt (lenSq a)

@[always_inline] def normalize (a : Vec3) : Vec3 :=
  let l2 := lenSq a
  if l2 > 1.0e-30 then
    let inv := 1.0 / Float.sqrt l2
    ⟨a.x * inv, a.y * inv, a.z * inv⟩
  else
    ⟨0.0, 1.0, 0.0⟩

@[always_inline] def min (a b : Vec3) : Vec3 :=
  ⟨fmin a.x b.x, fmin a.y b.y, fmin a.z b.z⟩

@[always_inline] def max (a b : Vec3) : Vec3 :=
  ⟨fmax a.x b.x, fmax a.y b.y, fmax a.z b.z⟩

@[always_inline] def lerp (a b : Vec3) (t : Float) : Vec3 :=
  ⟨flerp a.x b.x t, flerp a.y b.y t, flerp a.z b.z t⟩

@[always_inline] def reflect (v n : Vec3) : Vec3 :=
  let d2 := 2.0 * dot v n
  ⟨v.x - d2 * n.x, v.y - d2 * n.y, v.z - d2 * n.z⟩

@[always_inline] def refract (uv n : Vec3) (etaiOverEtat : Float) : Vec3 :=
  let cosTheta := fmin (-(dot uv n)) 1.0
  let rOutPerp := scale (add uv (scale n cosTheta)) etaiOverEtat
  let rOutParallel := scale n (-Float.sqrt (Float.abs (1.0 - lenSq rOutPerp)))
  add rOutPerp rOutParallel

@[always_inline] def exp (a : Vec3) : Vec3 :=
  ⟨Float.exp a.x, Float.exp a.y, Float.exp a.z⟩

@[always_inline] def maxComp (a : Vec3) : Float := fmax a.x (fmax a.y a.z)

@[always_inline] def luminance (c : Vec3) : Float :=
  0.2126 * c.x + 0.7152 * c.y + 0.0722 * c.z

@[always_inline] def comp (a : Vec3) (axis : Nat) : Float :=
  match axis with
  | 0 => a.x
  | 1 => a.y
  | _ => a.z

instance : Add Vec3 := ⟨add⟩
instance : Sub Vec3 := ⟨sub⟩
instance : Mul Vec3 := ⟨mul⟩
instance : Neg Vec3 := ⟨neg⟩
instance : HMul Vec3 Float Vec3 := ⟨scale⟩
instance : HMul Float Vec3 Vec3 := ⟨fun s v => scale v s⟩

end Vec3

/-- Duff et al. (JCGT 2017) singularity-free orthonormal basis around unit normal `n`. -/
@[always_inline] def buildONB (n : Vec3) : Vec3 × Vec3 :=
  let sign : Float := if n.z >= 0.0 then 1.0 else -1.0
  let a : Float := -1.0 / (sign + n.z)
  let b : Float := n.x * n.y * a
  let t : Vec3 := ⟨1.0 + sign * n.x * n.x * a, sign * b, -sign * n.x⟩
  let bt : Vec3 := ⟨b, sign + n.y * n.y * a, -n.y⟩
  (t, bt)

@[always_inline] def localToWorld (lx ly lz : Float) (n : Vec3) : Vec3 :=
  let (t, bt) := buildONB n
  ⟨lx * t.x + ly * bt.x + lz * n.x,
   lx * t.y + ly * bt.y + lz * n.y,
   lx * t.z + ly * bt.z + lz * n.z⟩

/-! ## Unboxed SplitMix64 PRNG & Quasi-Random Samplers -/

@[always_inline] def hashU64 (x : UInt64) : UInt64 :=
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

@[always_inline] def seedPixel (px py sampleIdx frameSeed : UInt64) : UInt64 :=
  hashU64 (px * 0x9E3779B185EBCA87 ^^^ (py * 0xC2B2AE3D27D4EB4F) ^^^
           (sampleIdx * 0x165667B19E3779F9) ^^^ (frameSeed * 0x27D4EB2F165667C5 + 0x7F4A7C15))

@[always_inline] def rngNextU64 (state : UInt64) : UInt64 × UInt64 :=
  let state' := state + 0x9E3779B97F4A7C15
  (hashU64 state', state')

/-- Uniform random Float in `[0, 1)` with full 53-bit mantissa precision. -/
@[always_inline] def rngFloat (state : UInt64) : Float × UInt64 :=
  let (bits, state') := rngNextU64 state
  let u := (bits >>> 11).toFloat * (1.0 / 9007199254740992.0)
  (u, state')

/-- Cranley-Patterson rotated R2 low-discrepancy 2D subpixel sample in `[0, 1)^2`. -/
@[always_inline] def r2Subpixel (sampleIdx : UInt32) (cpX cpY : Float) : Float × Float :=
  let n := sampleIdx.toFloat
  let a1 := 0.75487766624669276005
  let a2 := 0.56984029099805326591
  let u := cpX + a1 * n
  let v := cpY + a2 * n
  (u - Float.floor u, v - Float.floor v)

/-- Uniform disk sample via concentric polar mapping. -/
@[always_inline] def sampleUnitDisk (state : UInt64) : Float × Float × UInt64 :=
  let (u1, s1) := rngFloat state
  let (u2, s2) := rngFloat s1
  let r := Float.sqrt u1
  let theta := twoPi * u2
  (r * Float.cos theta, r * Float.sin theta, s2)

/-- Cosine-weighted hemisphere direction around unit normal `n` (PDF = cosTheta / pi). -/
@[always_inline] def sampleCosineHemisphere (n : Vec3) (state : UInt64) : Vec3 × Float × UInt64 :=
  let (u1, s1) := rngFloat state
  let (u2, s2) := rngFloat s1
  let r := Float.sqrt u1
  let phi := twoPi * u2
  let lx := r * Float.cos phi
  let ly := r * Float.sin phi
  let lz := Float.sqrt (fmax 0.0 (1.0 - u1))
  let dir := localToWorld lx ly lz n
  (dir, lz * invPi, s2)

/-- Uniform unit sphere vector for isotropic fuzz / volumetric scatter. -/
@[always_inline] def sampleUnitSphere (state : UInt64) : Vec3 × UInt64 :=
  let (u1, s1) := rngFloat state
  let (u2, s2) := rngFloat s1
  let z := 1.0 - 2.0 * u1
  let r := Float.sqrt (fmax 0.0 (1.0 - z * z))
  let phi := twoPi * u2
  (⟨r * Float.cos phi, r * Float.sin phi, z⟩, s2)

/-! ## Axis-Aligned Bounding Box (for SAH BVH Construction) -/

structure AABB where
  min : Vec3
  max : Vec3
  deriving Repr, Inhabited

namespace AABB

def empty : AABB :=
  ⟨⟨rayInf, rayInf, rayInf⟩, ⟨-rayInf, -rayInf, -rayInf⟩⟩

@[always_inline] def union (a b : AABB) : AABB :=
  ⟨Vec3.min a.min b.min, Vec3.max a.max b.max⟩

@[always_inline] def extendPt (a : AABB) (p : Vec3) : AABB :=
  ⟨Vec3.min a.min p, Vec3.max a.max p⟩

@[always_inline] def centroid (a : AABB) : Vec3 :=
  ⟨0.5 * (a.min.x + a.max.x), 0.5 * (a.min.y + a.max.y), 0.5 * (a.min.z + a.max.z)⟩

@[always_inline] def surfaceArea (a : AABB) : Float :=
  let dx := fmax 0.0 (a.max.x - a.min.x)
  let dy := fmax 0.0 (a.max.y - a.min.y)
  let dz := fmax 0.0 (a.max.z - a.min.z)
  2.0 * (dx * dy + dy * dz + dz * dx)

@[always_inline] def maxExtentAxis (a : AABB) : Nat :=
  let dx := a.max.x - a.min.x
  let dy := a.max.y - a.min.y
  let dz := a.max.z - a.min.z
  if dx >= dy && dx >= dz then 0
  else if dy >= dz then 1
  else 2

end AABB

end TheMeanLeanRayTracingMachine
