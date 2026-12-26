module

public import QD.Defs.M5.Linear
public import QD.Lib.Eigenbasis
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Library: the pairing bound and `|det Z| ≤ ς(Z)`

`|f^* g| ≤ ‖f‖ ‖g‖` (moved from the proof of Lemma 5.17, `Proofs/M1Exit/Core.lean`) and `|det Z| ≤ ς(Z)` for a square complex
matrix (moved from the proof of Proposition 9.1, `Proofs/M5Minors/Linear.lean`): `|det Z|² = det(Z^*Z)` is the product of the
eigenvalues of `Z^*Z`, and each square root is at most its factor `max(1, ·)` of `ς`.
-/

public section

open scoped Matrix ComplexOrder

open QD.Lib

namespace QD.Lib.DetBounds

/-- `|f^* g| ≤ ‖f‖ ‖g‖`. -/
lemma norm_dot_le_nv {n : Type*} [Fintype n] (f g : n → ℂ) : ‖star f ⬝ᵥ g‖ ≤ nv f * nv g := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact norm_inner_le_norm _ _

/-- `|det Z| ≤ ς(Z)`. -/
lemma norm_det_le_vs {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) : ‖Z.det‖ ≤ varsigma Z := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self Z
  have he : ∀ i, 0 ≤ hA.eigenvalues i := (Matrix.posSemidef_conjTranspose_mul_self Z).eigenvalues_nonneg
  have h : (Zᴴ * Z).det = ((∏ i, hA.eigenvalues i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact hA.det_eq_prod_eigenvalues
  have h2 : ‖Z.det‖ ^ 2 = ∏ i, hA.eigenvalues i := by
    apply Complex.ofReal_injective
    rw [← h, Matrix.det_mul, Matrix.det_conjTranspose, Complex.ofReal_pow]
    exact (Complex.conj_mul' _).symm
  have h3 : ‖Z.det‖ = ∏ i, √(hA.eigenvalues i) := by
    rw [← Real.sqrt_sq (norm_nonneg Z.det), h2, Real.sqrt_prod _ fun i _ => he i]
  rw [h3, varsigma]
  exact Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => le_max_right _ _

end QD.Lib.DetBounds
