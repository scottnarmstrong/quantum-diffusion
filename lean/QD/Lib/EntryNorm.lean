module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: entrywise domination by a real kernel bounds the operator norm
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.EntryNorm

/-- Entrywise domination by a real kernel bounds the operator norm. -/
lemma norm_le_of_entry_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (K : Matrix n n ℝ)
    (hK : ∀ x y, ‖A x y‖ ≤ K x y) : ‖A‖ ≤ ‖cplx K‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set w : EuclideanSpace ℂ n := WithLp.toLp 2 fun y => ((‖v.ofLp y‖ : ℝ) : ℂ) with hw
  have hwv : ‖w‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [hw, Complex.norm_real, norm_norm]
  have hpt : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ≤
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K) w).ofLp x‖ := by
    intro x
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, hw, cplx, Matrix.map_apply]
    have e : ∑ y, ((K x y : ℝ) : ℂ) * ((‖v.ofLp y‖ : ℝ) : ℂ) = ((∑ y, K x y * ‖v.ofLp y‖ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ =>
      mul_nonneg ((norm_nonneg _).trans (hK x y)) (norm_nonneg _))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x y) (norm_nonneg _)
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K) w‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2)
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)‖ * ‖w‖ := (Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)).le_opNorm w
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx K)‖ * ‖v‖ := by rw [hwv]

end QD.Lib.EntryNorm
