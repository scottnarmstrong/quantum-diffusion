module

public import QD.Defs.M1.Matrices

/-!
# Library: site traces and the two-resolvent matrix

The normalized site trace of `Z diag(w) Z'` is `𝒳(Z, Z')` applied to `w`, and interchanging the two orbital matrices
transposes `𝒳`.
-/

public section

open scoped Matrix

namespace QD.Lib

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] [DecidableEq σ] in
/-- Interchanging the two orbital matrices transposes the two-resolvent matrix. -/
theorem twoRes_swap (Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ) : twoRes Z' Z = (twoRes Z Z')ᵀ := by
  ext x y
  simp only [twoRes, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- `⟨Z diag(w) Z'⟩ₓ = ∑_y 𝒳(Z, Z')ₓᵧ w_y`: each diagonal entry of the product is a sum over the middle index, and the sums
over the two orbital indices are moved inside the sum over the middle site. -/
theorem siteTrace_mul_orbDiag_mul (Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (w : σ → ℂ) (x : σ) :
    siteTrace (Z * orbDiag w * Z') x = (twoRes Z Z' *ᵥ w) x := by
  have entry : ∀ a : Fin M, (Z * orbDiag w * Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x, a) (x, a) =
      ∑ y, ∑ b : Fin M, Z (x, a) (y, b) * Z' (y, b) (x, a) * w y := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [orbDiag, Matrix.mul_diagonal, mul_right_comm]
  have row : (twoRes Z Z' *ᵥ w) x = (M : ℂ)⁻¹ * ∑ y, ∑ a : Fin M, ∑ b : Fin M, Z (x, a) (y, b) * Z' (y, b) (x, a) * w y := by
    simp only [Matrix.mulVec, dotProduct, twoRes, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [row, siteTrace, Finset.sum_congr rfl fun a _ => entry a, Finset.sum_comm]

end QD.Lib
