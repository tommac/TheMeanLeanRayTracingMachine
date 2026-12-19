/-
  TheMeanLeanRayTracingMachine.FloatLit
  Compile-time IEEE-754 binary64 scientific literal elaborator.
  Evaluates every floating-point literal (`0.0`, `1.0`, `1.0e-12`, `1.0e30`, ...)
  at compile time into `Float.ofBits <uint64>`, completely preventing runtime
  GMP `Float.ofScientific` calls when Lean's ANF CSE merges `Bool` arguments across branches!
-/
import Lean

namespace TheMeanLeanRayTracingMachine.FloatLit

@[term_elab scientific]
def elabFastScientific : Lean.Elab.Term.TermElab := fun stx _ => do
  let s : Lean.TSyntax `scientific := ⟨stx⟩
  let (m, sign, e) := s.getScientific
  let val : Float := Float.ofScientific m sign e
  let bits : UInt64 := val.toBits
  let numLit := Lean.Syntax.mkNumLit (toString bits.toNat)
  Lean.Elab.Term.elabTerm (← `(Float.ofBits ($numLit : UInt64))) (some (Lean.mkConst ``Float))

end TheMeanLeanRayTracingMachine.FloatLit
