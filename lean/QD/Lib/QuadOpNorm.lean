module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the operator norm bounds the quadratic form of a real matrix

`|ξᵗ A ξ| ≤ ‖A‖ |ξ|²`, `‖·‖ = matOpNorm`, in the `dotProduct` form that `IsLoewnerBetween` uses (`M12rangeClaim`,
§17.2, "(16.4) gives `½ c_* Id ⪯ a_J`").
-/

@[expose] public section

open Matrix

namespace QD.Lib.QuadOpNorm

theorem abs_dotProduct_mulVec_le_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (ξ : n → ℝ) :
    |dotProduct ξ (A *ᵥ ξ)| ≤ matOpNorm A * dotProduct ξ ξ := by
  set x : EuclideanSpace ℝ n := WithLp.toLp 2 ξ with hx
  have h1 : dotProduct ξ (A *ᵥ ξ) = inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
    rw [hx, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have h2 : dotProduct ξ ξ = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hx, EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [h1, h2, matOpNorm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x) (norm_nonneg x)).trans_eq ?_
  ring

end QD.Lib.QuadOpNorm
