module

public import QD.Defs.M1.Matrices
public import QD.Lib.MatrixNorms

/-!
# Library: three basic facts on complex matrices

The relative norm is unchanged by a sign, the operator norm of the transpose is at most that of the matrix, and
`w^* w = ∑ |wᵢ|²`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.MatrixBasics

/-- The relative norm is unchanged by a sign. -/
theorem relNorm_neg {σ : Type*} [Fintype σ] (Φ Y : Matrix σ σ ℂ) : relNorm Φ (-Y) = relNorm Φ Y := by
  unfold relNorm
  simp only [Matrix.neg_mulVec, dotProduct_neg, enorm_neg]

/-- `‖Aᵀ‖ ≤ ‖A‖` for the operator norm. -/
lemma norm_transpose_le_self {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Aᵀ‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h := QD.Lib.MatrixNorms.dual_bound (fun i x => A x i) (‖A‖ ^ 2) (sq_nonneg _) (fun u => by
    have := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A u
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using this) v.ofLp
  simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h

/-- `w^* w = ∑ |wᵢ|²`. -/
theorem star_dotProduct_self {m : Type*} [Fintype m] (w : m → ℂ) :
    star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => by rw [RCLike.star_def, RCLike.conj_mul]; rfl

end QD.Lib.MatrixBasics
