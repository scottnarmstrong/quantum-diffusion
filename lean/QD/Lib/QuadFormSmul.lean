module

public import QD.Defs.M13.Solution

/-!
# Library: homogeneity of the quadratic form `ξᵀ a ξ`

`quadForm_smul`: `quadForm a (t • w) = t² quadForm a w`. Copies in proofs stay.
-/

@[expose] public section

namespace QD.Lib.QuadFormSmul

lemma quadForm_smul (a : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    quadForm a (t • w) = t ^ 2 * quadForm a w := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end QD.Lib.QuadFormSmul
