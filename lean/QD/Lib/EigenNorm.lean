module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Library: the operator norm of a Hermitian matrix and its eigenvalues

`‖K‖ = ‖(μᵢ)ᵢ‖` (sup norm of the eigenvalues) and `|μᵢ| ≤ ‖K‖`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.EigenNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_eq_norm_eigenvalues {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ‖K‖ = ‖fun i => (hK.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hK.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rfl

lemma abs_eigenvalue_le {K : Matrix n n ℂ} (hK : K.IsHermitian) (i : n) :
    |hK.eigenvalues i| ≤ ‖K‖ := by
  rw [norm_eq_norm_eigenvalues hK]
  simpa using norm_le_pi_norm (fun i => (hK.eigenvalues i : ℂ)) i

end QD.Lib.EigenNorm
