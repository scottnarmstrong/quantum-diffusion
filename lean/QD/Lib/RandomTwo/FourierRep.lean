module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier representation of a smooth compactly supported function

proof of Theorem 1: "With `F̂(a) = ∫ e^{-iaE} F(E) dE` … `e^{-isH}φ = (2π)⁻¹ ∫ F̂(a) e^{-i(s-a)H}F₀(H)ψ da`".
In the form of `UnboundedSpectral.BorelCalculusFourier.Stmt`: `F(λ) = ∫ g(a) e^{-iaλ} da` with `g(a) = (2π)⁻¹ 𝓕F(-a/2π)`
(Mathlib's `𝓕` has the phase `e^{-2πi⟨v,w⟩}`), and `(1 + |a|) g(a)` integrable.
-/

@[expose] public section

open MeasureTheory Real
open scoped FourierTransform ContDiff

namespace QD.Lib.RandomTwo

/-- **Fourier inversion** in the phase convention of `BorelCalculusFourier`. -/
theorem exists_fourier_rep {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ g : ℝ → ℂ, Integrable g ∧ Integrable (fun b : ℝ => (1 + |b|) * ‖g b‖) ∧
      ∀ s : ℝ, F s = ∫ a : ℝ, g a * Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ))) := by
  set f : SchwartzMap ℝ ℂ := hc.toSchwartzMap hF
  set h : ℝ → ℂ := 𝓕 F
  have hfF : (f : ℝ → ℂ) = F := rfl
  have hh : h = ((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by rw [SchwartzMap.fourier_coe, hfF]
  have hint : Integrable h := by rw [hh]; exact (𝓕 f).integrable
  have hinv : FourierTransformInv.fourierInv h = F := hF.continuous.fourierInv_fourier_eq f.integrable hint
  have hint1 : Integrable (fun u : ℝ => ‖u‖ ^ 1 * ‖h u‖) := by rw [hh]; exact (𝓕 f).integrable_pow_mul volume 1
  set c : ℝ := -(2 * π)⁻¹
  have hc0 : c ≠ 0 := by simp [c, pi_ne_zero]
  have hπ : 0 < 2 * π := by positivity
  refine ⟨fun a => ((2 * π)⁻¹ : ℂ) * h (c * a), (hint.comp_mul_left' hc0).const_mul _, ?_, fun s => ?_⟩
  · have h2 : Integrable (fun u : ℝ => (2 * π)⁻¹ * (‖h u‖ + 2 * π * (‖u‖ ^ 1 * ‖h u‖))) :=
      (hint.norm.add (hint1.const_mul _)).const_mul _
    refine (h2.comp_mul_left' hc0).congr (Filter.Eventually.of_forall fun b => ?_)
    simp only [norm_mul, pow_one, Real.norm_eq_abs, c, abs_neg, abs_inv, abs_of_pos hπ, norm_inv,
      Complex.norm_ofNat, Complex.norm_real, abs_of_pos pi_pos]
    field_simp
  · set φ : ℝ → ℂ := fun v => Complex.exp (((2 * π * (v * s) : ℝ) : ℂ) * Complex.I) * h v
    have e : ∀ a : ℝ, ((2 * π)⁻¹ : ℂ) * h (c * a) * Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ))) =
        ((2 * π)⁻¹ : ℂ) * φ (c * a) := by
      intro a
      simp only [φ, c]
      have : (((2 * π * (-(2 * π)⁻¹ * a * s)) : ℝ) : ℂ) * Complex.I = -(Complex.I * (a : ℂ) * (s : ℂ)) := by
        push_cast
        field_simp
      rw [this]
      ring
    simp_rw [e]
    rw [integral_const_mul, Measure.integral_comp_mul_left φ c, ← hinv, fourierInv_eq']
    have hin : ∀ v : ℝ, inner ℝ v s = v * s := fun v => by simp [RCLike.inner_apply, mul_comm]
    simp only [φ, c, inv_neg, abs_neg, inv_inv, abs_of_pos hπ, hin, smul_eq_mul, Complex.real_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hπ.ne'), one_mul]

/-- The time shift: `e^{-isλ} F(λ) = ∫ g(a - s) e^{-iaλ} da`. -/
theorem fourier_rep_shift {F g : ℝ → ℂ}
    (hrep : ∀ s : ℝ, F s = ∫ a : ℝ, g a * Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ)))) (s t : ℝ) :
    Complex.exp (-(Complex.I * (s : ℂ) * (t : ℂ))) * F t =
      ∫ a : ℝ, g (a - s) * Complex.exp (-(Complex.I * (a : ℂ) * (t : ℂ))) := by
  have key := integral_sub_right_eq_self (μ := volume) (fun a : ℝ => g a * Complex.exp (-(Complex.I * ((a + s : ℝ) : ℂ) * (t : ℂ)))) s
  simp only [sub_add_cancel] at key
  rw [key, hrep t, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only
  push_cast
  have e : -(Complex.I * ((a : ℂ) + (s : ℂ)) * (t : ℂ)) = -(Complex.I * (s : ℂ) * (t : ℂ)) +
      -(Complex.I * (a : ℂ) * (t : ℂ)) := by ring
  rw [e, Complex.exp_add]
  ring

end QD.Lib.RandomTwo
