module

public import QD.Defs.M1.Shifted

/-!
# Library: `v_*(m, m̄) = Im m`
-/

public section

open scoped ComplexConjugate

namespace QD.Lib.VStarConj

/-- `v_*(m, m̄) = Im m`. -/
lemma vStarPair_conj (m : ℂ) : vStarPair m (conj m) = ((m.im : ℝ) : ℂ) := by
  unfold vStarPair
  rw [Complex.sub_conj]
  push_cast
  field_simp

end QD.Lib.VStarConj
