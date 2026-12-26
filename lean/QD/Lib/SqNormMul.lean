module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: operator norms from a Loewner bound of `X X^*`
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate

namespace QD.Lib.SqNormMul

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `X X^* ⪯ k W` then `‖X‖² ≤ k ‖W‖`, and the same after compressing by a matrix `P` on the left. -/
lemma sq_norm_mul_le {X W : Matrix n n ℂ} (P : Matrix n n ℂ) {k : ℝ} (hk : 0 ≤ k)
    (h : ((k : ℂ) • W - X * Xᴴ).PosSemidef) : ‖P * X‖ ^ 2 ≤ k * ‖P * W * Pᴴ‖ := by
  have h1 : (P * X) * (P * X)ᴴ ≤ (k : ℂ) • (P * W * Pᴴ) := by
    rw [Matrix.le_iff]
    have := h.mul_mul_conjTranspose_same P
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc] using this
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1
    (Matrix.posSemidef_self_mul_conjTranspose (P * X)).nonneg
  have h3 : ‖(P * X) * (P * X)ᴴ‖ = ‖P * X‖ ^ 2 := by
    rw [sq]
    exact CStarRing.norm_self_mul_star
  rwa [h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg hk] at h2

end QD.Lib.SqNormMul
