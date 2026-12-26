module

public import QD.Lib.MatrixNorms

/-!
# Library: sums of squared entries and the operator norm

The squared entries of a column sum to at most the squared operator norm, so those of an `M × M` matrix sum to at most
`M` times the squared operator norm.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.NormSq

variable {M : ℕ}

/-- The squared entries of a column sum to at most the squared operator norm. -/
lemma sum_norm_sq_col_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (q : n) :
    ∑ p, ‖A p q‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A (Pi.single q 1)
  have h1 : ∑ j, ‖(Pi.single q 1 : n → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single q (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [h1, mul_one] at h
  simpa using h

/-- `∑_{ab} |E_{ab}|² ≤ M ‖E‖²`. -/
lemma sum_sum_norm_sq_le (E : Matrix (Fin M) (Fin M) ℂ) : ∑ a, ∑ b, ‖E a b‖ ^ 2 ≤ M * ‖E‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun b _ => sum_norm_sq_col_le E b).trans_eq ?_
  simp

end QD.Lib.NormSq
