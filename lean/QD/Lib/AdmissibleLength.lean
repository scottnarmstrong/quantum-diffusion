module

public import QD.Defs.M9.Parameters
public import QD.Lib.BulkInterval

/-!
# Library: the lengths of an admissible run are at least one

The constraint `B > 1000 b₃` of the structural parameters gives `B ≥ 1`, hence `J_j ≥ J_0 = exp(M^c) ≥ 1`
(§3.1).
-/

public section

namespace QD.Lib.AdmissibleLength

/-- Every length `J_j` of a run with admissible parameters is at least one. -/
lemma one_le_lengthJ {p : M9.Params} (hp : p.Admissible) (M j : ℕ) : 1 ≤ lengthJ M p.B j := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hBmax, -⟩ := hp
  have h1 : 1000 * p.b₃ < p.B := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hBmax
  have hB : 1 ≤ p.B := by linarith
  exact (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB j)

end QD.Lib.AdmissibleLength
