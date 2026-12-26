module

public import QD.Lib.FourierProfile

/-!
# Library: Parseval for the transforms `χ̂` of real smooth compactly supported profiles

`∫ conj(χ̂₁) χ̂₂ = 2π ∫ χ₁χ₂` in the normalization of `QD.fourierR`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.FourierProfile
open scoped ContDiff Real FourierTransform InnerProductSpace ComplexConjugate

namespace QD.Lib.FourierParseval

variable {χ₁ χ₂ : ℝ → ℝ}

/-- **Parseval**: `∫ conj(χ̂₁) χ̂₂ = 2π ∫ χ₁χ₂`. -/
lemma integral_conj_fhat_mul (hχ₁ : ContDiff ℝ ∞ χ₁) (hc₁ : HasCompactSupport χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hc₂ : HasCompactSupport χ₂) :
    ∫ s, star (fhat χ₁ s) * fhat χ₂ s = ((2 * π * ∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) := by
  set g₁ := (hasCompactSupport_fC hc₁).toSchwartzMap (contDiff_fC hχ₁)
  set g₂ := (hasCompactSupport_fC hc₂).toSchwartzMap (contDiff_fC hχ₂)
  have hP := SchwartzMap.integral_inner_fourier_fourier g₁ g₂
  simp only [SchwartzMap.fourier_coe] at hP
  have h1 : (g₁ : ℝ → ℂ) = fC χ₁ := rfl
  have h2 : (g₂ : ℝ → ℂ) = fC χ₂ := rfl
  rw [h1, h2] at hP
  have hl : ∫ s, star (fhat χ₁ s) * fhat χ₂ s = ∫ s, (fun ξ => ⟪𝓕 (fC χ₁) ξ, 𝓕 (fC χ₂) ξ⟫_ℂ) (s / (2 * π)) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [fhat_eq, RCLike.inner_apply', Complex.star_def]
  rw [hl, Measure.integral_comp_div (fun ξ => ⟪𝓕 (fC χ₁) ξ, 𝓕 (fC χ₂) ξ⟫_ℂ) (2 * π), hP, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hr : ∫ x, ⟪fC χ₁ x, fC χ₂ x⟫_ℂ = ((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [fC, RCLike.inner_apply', Complex.conj_ofReal]
    push_cast
    ring
  rw [hr, Complex.real_smul]
  push_cast
  ring

end QD.Lib.FourierParseval
