module

public import QD.Lib.ContinuationInverses
public import QD.Proofs.PResponse.Normalize

/-!
# Proposition 17.1: equal signs (Step 3)

"For equal signs, `‖𝒴‖ ≤ CJ²`. … By (G5), `τ‖X_{s_J} - K_{s_J}‖ ≤ CM^{-0.43}`, so
`τ‖X_{s_J}‖ ≤ ½` for large `M`. This gives the bound by (17.3) … After division by `r²` both estimates therefore have
zero leading term."

* `norm_continuation_le_of`: `τ‖X‖ ≤ ½`, `‖S‖ ≤ 1` give `1 - τXS` invertible and `τ‖𝒴‖ ≤ 1` (`𝒴 = (1 - τXS)⁻¹X`).
* `equal_lines_le`: both lines of (17.4) with `ū = 0` are at most `r^{-2}‖Y‖` times the test norms.
* `tau_norm_le_of_sameSign`: `τ‖X‖ ≤ τ‖K‖ + h^{-2}‖X - K‖` (the (G5) same-sign error is `h^{-2}‖X - K‖`, `h^{-2} = τ + η`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.PResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`‖𝒴‖ ≤ J²`** (proof of Proposition 17.1): `τ‖X‖ ≤ ½` and `‖S‖ ≤ 1` give `1 - τXS` invertible and
`τ‖𝒴‖ ≤ 1`. -/
theorem norm_continuation_le_of {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {X : Matrix n n ℂ}
    (hX : τ * ‖X‖ ≤ 1 / 2) :
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧ τ * ‖continuation S τ X‖ ≤ 1 := by
  have hA : ‖(τ : ℂ) • (X * cplx S)‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have h1 := norm_mul_le X (cplx S)
    have h2 := mul_le_mul_of_nonneg_left hS (norm_nonneg X)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq (mul_one _))) hτ.le
    linarith
  obtain ⟨hU, hinv⟩ := QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le hA (by norm_num)
  refine ⟨hU, ?_⟩
  rw [continuation]
  have h2 : ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹‖ ≤ 2 := by
    have e : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
    rwa [e] at hinv
  have := norm_mul_le (1 - (τ : ℂ) • (X * cplx S))⁻¹ X
  have := norm_nonneg X
  have := norm_nonneg (1 - (τ : ℂ) • (X * cplx S))⁻¹
  nlinarith

/-- `τ‖X‖ ≤ τ‖K‖ + (τ + η)‖X - K‖` for `η ≥ 0`. -/
lemma tau_norm_le {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (X K : Matrix n n ℂ) :
    τ * ‖X‖ ≤ τ * ‖K‖ + (τ + η) * ‖X - K‖ := by
  have h1 : ‖X‖ ≤ ‖K‖ + ‖X - K‖ := by
    have := norm_add_le K (X - K)
    rwa [add_sub_cancel] at this
  have := norm_nonneg (X - K)
  nlinarith

variable {Λ : Finset Site}

/-- **Equal signs, both lines** (proof of Proposition 17.1):
`|⟨f₂, Yf₁⟩_r| ≤ r^{-2}‖Y‖‖f_{2,r}‖‖f_{1,r}‖` and
`‖r^{-2}Yf_{1,r}‖ + ‖r^{-2}Yᵗf_{1,r}‖ ≤ 2r^{-2}‖Y‖‖f_{1,r}‖`. -/
theorem equal_lines_le {r : ℝ} (hr : 0 < r) (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Matrix Λ Λ ℂ) :
    ‖testPairing r f₂ Y f₁‖ ≤ r ^ (-2 : ℤ) * matOpNorm Y * scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
        scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1) ∧
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1)) +
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1)) ≤
        2 * (r ^ (-2 : ℤ) * matOpNorm Y * scaledNorm r (fun x : Λ => sampleScaled r f₁ x.1)) := by
  refine ⟨norm_testPairing_le hr f₂ f₁ Y, ?_⟩
  have hr2 : ‖(((r ^ (-2 : ℤ) : ℝ) : ℂ))‖ = r ^ (-2 : ℤ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _)]
  rw [scaledNorm_smul, scaledNorm_smul, hr2]
  have h1 := scaledNorm_mulVec_le hr.le Y (fun x : Λ => sampleScaled r f₁ x.1)
  have h2 := scaledNorm_mulVec_le hr.le Yᵀ (fun x : Λ => sampleScaled r f₁ x.1)
  rw [matOpNorm_transpose] at h2
  have h0 : 0 ≤ r ^ (-2 : ℤ) := zpow_nonneg hr.le _
  nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_left h2 h0]

end QD.PResponse
