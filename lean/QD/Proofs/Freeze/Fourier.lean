module

public import QD.Defs.M15.Upsilon
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import QD.Lib.FourierProfile

/-!
# Proposition 20.2: the Fourier transform of the window profile

For a real smooth `f` of compact support, `f̂(ω) = ∫ e^{-iωθ} f(θ) dθ` is continuous,
bounded and integrable, the inversion formula `f(θ) = (2π)⁻¹ ∫ e^{iωθ} f̂(ω) dω` holds, and the window `λ ↦ f((u - λ)/δ')`
has the transform `∫ e^{iωλ/δ'} f((u - λ)/δ') dλ = δ' e^{iωu/δ'} f̂(ω)` ("integration of `U_λ` against `e^{iωλ/δ'}`").
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff Real FourierTransform

namespace QD.Freeze

open QD.Lib.FourierProfile

variable {f : ℝ → ℝ}

lemma integrable_norm_fhat_sq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable fun w => ‖fhat f w‖ ^ 2 := by
  have hi := (integrable_fhat hf hc).norm
  refine (hi.mul_const (∫ θ, ‖fC f θ‖)).mono' ((continuous_fhat hf hc).norm.pow 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (norm_fhat_le w) (norm_nonneg _)

/-- **Fourier inversion**: `∫ e^{iωθ} f̂(ω) dω = 2π f(θ)`. -/
lemma integral_exp_mul_fhat (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (θ : ℝ) :
    ∫ w : ℝ, cexp (I * w * θ) * fhat f w = 2 * π * (f θ : ℂ) := by
  have hinv := congrFun ((contDiff_fC hf).continuous.fourierInv_fourier_eq (integrable_fC hf hc)
    (integrable_fourier_fC hf hc)) θ
  rw [Real.fourierInv_eq'] at hinv
  have hsub := Measure.integral_comp_mul_left (fun w : ℝ => cexp (I * w * θ) * fhat f w) (2 * π)
  have h2 : (fun x : ℝ => cexp (I * ((2 * π * x : ℝ) : ℂ) * θ) * fhat f (2 * π * x)) =
      fun x : ℝ => cexp (↑(2 * π * inner ℝ x θ) * I) • 𝓕 (fC f) x := by
    ext x
    rw [fhat_eq, smul_eq_mul]
    congr 2
    · simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    · field_simp
  simp only [h2, hinv] at hsub
  rw [abs_of_pos (by positivity), real_smul] at hsub
  change (f θ : ℂ) = _ at hsub
  generalize (∫ w : ℝ, cexp (I * w * θ) * fhat f w) = X at hsub ⊢
  rw [hsub]
  push_cast
  field_simp

/-- **The transform of the window**: `∫ e^{iωλ/δ'} f((u - λ)/δ') dλ = δ' e^{iωu/δ'} f̂(ω)`. -/
lemma integral_window_exp {δ' : ℝ} (hδ' : 0 < δ') (w u : ℝ) :
    ∫ l : ℝ, cexp (I * w * l / δ') * (f ((u - l) / δ') : ℂ) = δ' * cexp (I * w * u / δ') * fhat f w := by
  have h1 := integral_sub_left_eq_self (fun x : ℝ => cexp (I * w * (u - x) / δ') * (f (x / δ') : ℂ)) volume u
  have h1' : (fun l : ℝ => cexp (I * w * l / δ') * (f ((u - l) / δ') : ℂ)) =
      fun l : ℝ => cexp (I * w * (u - ((u - l : ℝ) : ℂ)) / δ') * (f ((u - l) / δ') : ℂ) := by
    ext l
    push_cast
    ring_nf
  rw [h1', h1]
  have h2 := Measure.integral_comp_div (fun x : ℝ => cexp (I * w * (u - δ' * x) / δ') * (f x : ℂ)) δ'
  have hδc : (δ' : ℂ) ≠ 0 := by exact_mod_cast hδ'.ne'
  have h3 : (fun x : ℝ => cexp (I * w * (u - δ' * ((x / δ' : ℝ) : ℂ)) / δ') * (f (x / δ') : ℂ)) =
      fun x : ℝ => cexp (I * w * (u - x) / δ') * (f (x / δ') : ℂ) := by
    ext x
    push_cast
    field_simp
  simp only [h3] at h2
  rw [h2, abs_of_pos hδ', real_smul]
  unfold fhat fourierR fC
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1
  ext x
  rw [smul_eq_mul, mul_assoc (δ' : ℂ), ← mul_assoc (cexp _), ← Complex.exp_add]
  congr 3
  field_simp
  ring

end QD.Freeze
