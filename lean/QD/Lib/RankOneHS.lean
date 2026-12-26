module

public import QD.Lib.Approx

/-!
# Library: the Hilbert–Schmidt norm of a rank-one matrix

`‖p qᵗ‖²_HS = (∑ ‖p‖²)(∑ ‖q‖²)` for rectangular rank-one matrices over arbitrary finite index types. A block of a rank-one
orbital matrix is such a matrix, by definition.
-/

public section

namespace QD.Lib.RankOneHS

variable {m n : Type*} [Fintype m] [Fintype n]

lemma hsNorm_vecMulVec_sq (p : m → ℂ) (q : n → ℂ) :
    hsNorm (Matrix.vecMulVec p q) ^ 2 = (∑ i, ‖p i‖ ^ 2) * ∑ j, ‖q j‖ ^ 2 := by
  rw [QD.Lib.Approx.hsNorm_sq_eq_sum, Finset.sum_mul_sum]
  simp only [Matrix.vecMulVec_apply, norm_mul, mul_pow]

end QD.Lib.RankOneHS
