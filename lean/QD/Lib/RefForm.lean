module

public import QD.Defs.M1.Transforms

/-!
# Library: the reference form of §5 is the reference form of §3

The factorisation `1 - S + τ TᵗT = Tᵗ(𝒦 + τ)T` (proof of Lemma 5.11) identifies `refU S τ T` with
`generalMinForm S τ (TᵗT)`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.RefForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The factorisation `1 - S + τ TᵗT = Tᵗ(𝒦 + τ)T` identifies the reference form with the minimum. -/
lemma refU_eq_generalMinForm (S : Matrix n n ℝ) (τ : ℝ) (T : Matrix n n ℂ) (hT : IsUnit T)
    (hA : IsUnit (1 - cplx S + (τ : ℂ) • (Tᵀ * T))) : refU S τ T = generalMinForm S τ (Tᵀ * T) := by
  have hTd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hTtd : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  set A := 1 - cplx S + (τ : ℂ) • (Tᵀ * T) with hAdef
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA
  set K := refK S T with hK
  have h1 : (T⁻¹)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hTd, Matrix.transpose_one]
  have hKτ : K + (τ : ℂ) • 1 = (T⁻¹)ᵀ * A * T⁻¹ := by
    have h2 : (T⁻¹)ᵀ * (Tᵀ * T) * T⁻¹ = 1 := by
      rw [← Matrix.mul_assoc (T⁻¹)ᵀ, h1, Matrix.one_mul, Matrix.mul_nonsing_inv _ hTd]
    rw [hAdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h2, hK, refK]
  have hinv : (K + (τ : ℂ) • 1)⁻¹ = T * A⁻¹ * Tᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hKτ]
    have : (T⁻¹)ᵀ * A * T⁻¹ * (T * A⁻¹ * Tᵀ) = (T⁻¹)ᵀ * (A * (T⁻¹ * T) * A⁻¹) * Tᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.nonsing_inv_mul _ hTd, Matrix.mul_one, Matrix.mul_nonsing_inv _ hAd, Matrix.mul_one, h1]
  have hunit : IsUnit (K + (τ : ℂ) • 1).det := by
    rw [hKτ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((Matrix.isUnit_nonsing_inv_det _ hTd).mul hAd).mul (Matrix.isUnit_nonsing_inv_det _ hTd)
  have hF : refF τ K = 1 - (τ : ℂ) • (T * A⁻¹ * Tᵀ) := by
    have h3 : K * (K + (τ : ℂ) • 1)⁻¹ = (K + (τ : ℂ) • 1 - (τ : ℂ) • 1) * (K + (τ : ℂ) • 1)⁻¹ := by
      rw [add_sub_cancel_right]
    rw [refF, h3, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.smul_mul, Matrix.one_mul, hinv]
  rw [refU, ← hK, hF, generalMinForm, ← hAdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end QD.Lib.RefForm
