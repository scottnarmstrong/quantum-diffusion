module

public import QD.Proofs.M5Groups.OneGroup

/-!
# Logarithmic moments from the inverse moment

If `𝔼|P|^{-a} ≤ D (𝔼|P|²)^{-a/2}`, then `log|P|` is integrable and
`log ‖P‖₂ - (log D)/a ≤ 𝔼 log|P| ≤ log ‖P‖₂` (Jensen through `log x ≤ x - 1`, for `|P|²` and for `|P|^{-a}`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace QD.M5Groups

variable {κ : Type} [Fintype κ]

lemma abs_log_le {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : |Real.log u| ≤ u ^ 2 + u ^ (-a) / a := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [Real.log_zero, Real.zero_rpow (by linarith), abs_zero, zero_div]
    norm_num
  have hpow : 0 < u ^ (-a) := Real.rpow_pos_of_pos hu _
  rcases le_or_gt 1 u with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_sub_one_of_pos hu
    have : 0 ≤ u ^ (-a) / a := by positivity
    nlinarith
  · rw [abs_of_neg (Real.log_neg hu h1)]
    have h := Real.log_le_sub_one_of_pos hpow
    rw [Real.log_rpow hu] at h
    have : -Real.log u ≤ u ^ (-a) / a := by
      rw [le_div_iff₀ ha]
      linarith
    nlinarith [sq_nonneg u]

/-- **Logarithmic moments.** -/
theorem log_bounds {P : MvPolynomial κ ℂ} {a D : ℝ} (ha : 0 < a) (hpos : 0 < m2 P) (hD : 0 < D)
    (hb : ∫⁻ x, ‖evalR P x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤ ENNReal.ofReal D * ENNReal.ofReal (m2 P) ^ (-(a / 2))) :
    Integrable (fun x => Real.log ‖evalR P x‖) (stdGaussianVec κ) ∧
      Real.log √(m2 P) - Real.log D / a ≤ ∫ x, Real.log ‖evalR P x‖ ∂stdGaussianVec κ ∧
      ∫ x, Real.log ‖evalR P x‖ ∂stdGaussianVec κ ≤ Real.log √(m2 P) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  set E := D * m2 P ^ (-(a / 2)) with hE
  have hEpos : 0 < E := mul_pos hD (Real.rpow_pos_of_pos hpos _)
  have hb' : ∫⁻ x, ‖evalR P x‖ₑ ^ (-a) ∂stdGaussianVec κ ≤ ENNReal.ofReal E := by
    rwa [hE, ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_rpow_of_pos hpos]
  set g : (κ → ℝ) → ℝ := fun x => ‖evalR P x‖ ^ (-a)
  have hgm : Measurable g := (measurable_evalR P).norm.pow_const _
  have hg_le : ∀ x, ENNReal.ofReal (g x) ≤ ‖evalR P x‖ₑ ^ (-a) := fun x => by
    rcases (norm_nonneg (evalR P x)).eq_or_lt with h0 | h0
    · simp only [g, ← h0, Real.zero_rpow (show -a ≠ 0 by linarith), ENNReal.ofReal_zero]
      exact zero_le
    · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos h0]
  have hglint : ∫⁻ x, ENNReal.ofReal (g x) ∂stdGaussianVec κ ≤ ENNReal.ofReal E := (lintegral_mono hg_le).trans hb'
  have hgint : Integrable g (stdGaussianVec κ) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact lt_of_le_of_lt hglint ENNReal.ofReal_lt_top
  have hgE : ∫ x, g x ∂stdGaussianVec κ ≤ E := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) hgm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hEpos.le hglint
  have hae : ∀ᵐ x ∂stdGaussianVec κ, 0 < ‖evalR P x‖ := by
    have hfin : ∫⁻ x, ‖evalR P x‖ₑ ^ (-a) ∂stdGaussianVec κ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb'
    filter_upwards [ae_lt_top ((measurable_evalR P).enorm.pow_const _) hfin] with x hx
    rw [norm_pos_iff]
    intro h0
    rw [h0, enorm_zero, ENNReal.zero_rpow_of_neg (by linarith)] at hx
    exact lt_irrefl _ hx
  have hsq := integrable_norm_evalR_sq P
  have hlog : Integrable (fun x => Real.log ‖evalR P x‖) (stdGaussianVec κ) := by
    refine (hsq.add (hgint.div_const a)).mono' ((measurable_evalR P).norm.log).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_le ha (norm_nonneg _)
  refine ⟨hlog, ?_, ?_⟩
  · -- `-a log|P| ≤ |P|^{-a}/E + log E - 1`
    have hpt : ∀ᵐ x ∂stdGaussianVec κ, -a * Real.log ‖evalR P x‖ ≤ g x / E + (Real.log E - 1) := by
      filter_upwards [hae] with x hx
      have hgx : 0 < g x := Real.rpow_pos_of_pos hx _
      have h := Real.log_le_sub_one_of_pos (div_pos hgx hEpos)
      rw [Real.log_div hgx.ne' hEpos.ne', Real.log_rpow hx] at h
      linarith
    have hint := integral_mono_ae (hlog.const_mul (-a)) ((hgint.div_const E).add (integrable_const _)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (hgint.div_const E) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul] at hint
    have h1 : (∫ x, g x ∂stdGaussianVec κ) / E ≤ 1 := (div_le_one hEpos).2 hgE
    have hlogE : Real.log E = Real.log D - a * Real.log √(m2 P) := by
      rw [hE, Real.log_mul hD.ne' (Real.rpow_pos_of_pos hpos _).ne', Real.log_rpow hpos, Real.log_sqrt hpos.le]
      ring
    have h2 : -a * ∫ x, Real.log ‖evalR P x‖ ∂stdGaussianVec κ ≤ Real.log D - a * Real.log √(m2 P) := by
      linarith
    have h3 : Real.log D / a * a = Real.log D := div_mul_cancel₀ _ ha.ne'
    nlinarith
  · -- `2 log|P| - log 𝔼|P|² ≤ |P|²/𝔼|P|² - 1`
    have hpt : ∀ᵐ x ∂stdGaussianVec κ,
        2 * Real.log ‖evalR P x‖ ≤ ‖evalR P x‖ ^ 2 / m2 P + (Real.log (m2 P) - 1) := by
      filter_upwards [hae] with x hx
      have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hx 2) hpos)
      rw [Real.log_div (pow_pos hx 2).ne' hpos.ne', Real.log_pow] at h
      push_cast at h
      linarith
    have hint := integral_mono_ae (hlog.const_mul 2) ((hsq.div_const _).add (integrable_const _)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (hsq.div_const _) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul, ← m2, div_self hpos.ne'] at hint
    rw [Real.log_sqrt hpos.le]
    linarith

end QD.M5Groups
