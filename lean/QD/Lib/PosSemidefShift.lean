module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

/-!
# Library: lowering a scalar Loewner bound

If `A - c • 1 ⪰ 0` and `r ≤ c` (real), then `A - r • 1 ⪰ 0`.
-/

@[expose] public section

open scoped ComplexOrder

namespace QD.Lib.PosSemidefShift

/-- **A lower Loewner bound may be decreased**: `A - c • 1 ⪰ 0` and `r ≤ c` give `A - r • 1 ⪰ 0`. -/
lemma posSemidef_sub_smul_of_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {c r : ℝ}
    (h : (A - (c : ℂ) • 1).PosSemidef) (hr : r ≤ c) : (A - (r : ℂ) • 1).PosSemidef := by
  have e : A - (r : ℂ) • 1 = (A - (c : ℂ) • 1) + (((c - r : ℝ)) : ℂ) • 1 := by
    push_cast
    rw [sub_smul]
    abel
  rw [e]
  exact h.add (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hr))

end QD.Lib.PosSemidefShift
