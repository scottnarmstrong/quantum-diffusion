module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: Schur's test

The `ℓ²` operator norm of a square complex matrix is at most `B` when all its absolute row and column sums are.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Schur

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Schur's test for row and column sums. -/
lemma norm_le_of_row_col_sum (A : Matrix n n ℂ) {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ x, ∑ y, ‖A x y‖ ≤ B)
    (hcol : ∀ y, ∑ x, ‖A x y‖ ≤ B) : ‖A‖ ≤ B := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have key : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2 ≤ B * ∑ y, ‖A x y‖ * ‖v.ofLp y‖ ^ 2 := by
    intro x
    have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ≤ ∑ y, ‖A x y‖ * ‖v.ofLp y‖ := by
      rw [Matrix.ofLp_toEuclideanCLM]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun y _ => norm_mul _ _
    have h2 : (∑ y, ‖A x y‖ * ‖v.ofLp y‖) ^ 2 ≤ (∑ y, ‖A x y‖) * ∑ y, ‖A x y‖ * ‖v.ofLp y‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => norm_nonneg _)
        (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) fun y _ => le_of_eq ?_
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (norm_nonneg _) (sq_nonneg _))
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)

end QD.Lib.Schur
