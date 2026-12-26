module

public import QD.Defs.M15.Upsilon
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Library: the transform `f̂(ω) = ∫ e^{-iωθ} f(θ) dθ` of a real smooth compactly supported profile

`fourierR g ω = 𝓕 g (ω/2π)` (Mathlib's normalization); for real `f ∈ C^∞_c`, `f̂` is continuous and integrable and
`|f̂| ≤ ∫|f|`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff Real FourierTransform

namespace QD.Lib.FourierProfile

variable {f : ℝ → ℝ}

/-- The complex profile `θ ↦ f(θ)`. -/
noncomputable def fC (f : ℝ → ℝ) : ℝ → ℂ := fun θ => (f θ : ℂ)

/-- The transform `f̂` of the profile (Proposition 20.2). -/
noncomputable def fhat (f : ℝ → ℝ) : ℝ → ℂ := fourierR (fC f)

lemma contDiff_fC (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fC f) :=
  ofRealCLM.contDiff.comp hf

lemma hasCompactSupport_fC (hc : HasCompactSupport f) : HasCompactSupport (fC f) :=
  hc.comp_left ofReal_zero

/-- `f̂(ω) = 𝓕 f (ω / 2π)` in Mathlib's normalization. -/
lemma fourierR_eq (g : ℝ → ℂ) (w : ℝ) : fourierR g w = 𝓕 g (w / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold fourierR
  congr 1
  ext θ
  congr 2
  push_cast
  field_simp

lemma integrable_fourier_fC (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (𝓕 (fC f)) := by
  have h := (𝓕 ((hasCompactSupport_fC hc).toSchwartzMap (contDiff_fC hf))).integrable (μ := volume)
  rwa [SchwartzMap.fourier_coe] at h

lemma continuous_fourier_fC (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Continuous (𝓕 (fC f)) := by
  have h := (𝓕 ((hasCompactSupport_fC hc).toSchwartzMap (contDiff_fC hf))).continuous
  rwa [SchwartzMap.fourier_coe] at h

lemma fhat_eq (w : ℝ) : fhat f w = 𝓕 (fC f) (w / (2 * π)) :=
  fourierR_eq _ w

lemma continuous_fhat (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Continuous (fhat f) := by
  have : fhat f = fun w => 𝓕 (fC f) (w / (2 * π)) := funext fhat_eq
  rw [this]
  exact (continuous_fourier_fC hf hc).comp (continuous_id.div_const _)

lemma integrable_fhat (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (fhat f) := by
  have : fhat f = fun w => 𝓕 (fC f) (w / (2 * π)) := funext fhat_eq
  rw [this]
  exact (integrable_fourier_fC hf hc).comp_div (by positivity)

lemma integrable_fC (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Integrable (fC f) :=
  (contDiff_fC hf).continuous.integrable_of_hasCompactSupport (hasCompactSupport_fC hc)

/-- `|f̂| ≤ ∫ |f|`. -/
lemma norm_fhat_le (w : ℝ) : ‖fhat f w‖ ≤ ∫ θ, ‖fC f θ‖ := by
  unfold fhat fourierR
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext θ
  rw [norm_smul, Complex.norm_exp]
  simp

end QD.Lib.FourierProfile
