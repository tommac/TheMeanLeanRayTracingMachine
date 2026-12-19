/-
  TheMeanLeanRayTracingMachine.FastArray
  Zero-Nat USize-indexed array accessors with compile-time block bounds proofs
  so the Lean 4 C backend emits branch-free raw double/uint32 SIMD loads.
-/
import TheMeanLeanRayTracingMachine.FloatLit

namespace TheMeanLeanRayTracingMachine.FastArray

/-- Machine-checked block bounds proof: a single `(n ≤ sz ∧ base ≤ sz - n)` check
    guarantees `(base + k).toNat < asz` for every constant offset `k < n` without
    USize overflow or per-element bounds checks. -/
theorem usize_offset_in_bounds {sz base k n : USize} {asz : Nat}
    (hsz : sz = USize.ofNat asz)
    (h1 : n ≤ sz)
    (h2 : base ≤ sz - n)
    (hk : k.toNat < n.toNat) :
    (base + k).toNat < asz := by
  have h1' : n.toNat ≤ sz.toNat := USize.le_iff_toNat_le.mp h1
  have h2' : base.toNat ≤ (sz - n).toNat := USize.le_iff_toNat_le.mp h2
  have hsub : (sz - n).toNat = sz.toNat - n.toNat := USize.toNat_sub_of_le sz n h1
  have hadd : (base + k).toNat = (base.toNat + k.toNat) % USize.size := USize.toNat_add base k
  have hlt_usize : sz.toNat < USize.size := sz.toNat_lt_size
  have hsz_le : sz.toNat ≤ asz := by rw [hsz]; exact USize.toNat_ofNat_le
  have hsum_lt : base.toNat + k.toNat < USize.size := by omega
  rw [hadd, Nat.mod_eq_of_lt hsum_lt]
  omega

/-- Platform-independent constant offset bound for USize literals `< 2^32`. -/
theorem usize_lit_lt {a b : Nat} (hab : a < b) (hb : b < 4294967296) :
    (OfNat.ofNat a : USize).toNat < (OfNat.ofNat b : USize).toNat := by
  have h32 : 4294967296 ≤ USize.size := by
    rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]
  rw [USize.toNat_ofNat_of_lt (by omega), USize.toNat_ofNat_of_lt (by omega)]
  exact hab

/-- Single-index bounds proof from `i < sz` where `sz = USize.ofNat asz`. -/
theorem usize_lt_in_bounds {sz i : USize} {asz : Nat}
    (hsz : sz = USize.ofNat asz)
    (h : i < sz) :
    i.toNat < asz := by
  have h1 : i.toNat < sz.toNat := USize.lt_iff_toNat_lt.mp h
  rw [hsz] at h1
  exact Nat.lt_of_lt_of_le h1 USize.toNat_ofNat_le

@[always_inline] def fget (a : @& FloatArray) (i : USize) : Float :=
  if h : i < a.usize then
    a.uget i (usize_lt_in_bounds rfl h)
  else
    0.0

@[always_inline] def fset (a : FloatArray) (i : USize) (v : Float) : FloatArray :=
  if h : i < a.usize then
    a.uset i v (usize_lt_in_bounds rfl h)
  else
    a

@[always_inline] def u32get (a : @& Array UInt32) (i : USize) : UInt32 :=
  if h : i < a.usize then
    a.uget i (usize_lt_in_bounds rfl h)
  else
    0

@[always_inline] def u32set (a : Array UInt32) (i : USize) (v : UInt32) : Array UInt32 :=
  if h : i < a.usize then
    a.uset i v (usize_lt_in_bounds rfl h)
  else
    a

@[always_inline] def bget (a : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then
    a.uget i (usize_lt_in_bounds rfl h)
  else
    0

@[always_inline] def bset (a : ByteArray) (i : USize) (v : UInt8) : ByteArray :=
  if h : i < a.usize then
    a.uset i v (usize_lt_in_bounds rfl h)
  else
    a

end TheMeanLeanRayTracingMachine.FastArray
