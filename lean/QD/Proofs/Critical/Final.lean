module

public import QD.Lib.MomentCutoff

/-!
# Proposition 22.2, Steps 5–6: the distance and the fourth moments

Lemma 22.5 bounds `d_BL(π_t, ρ_t)` by `C R^{-1} + 2ρ_t(|x| > 2R) + C R⁶ m`; Markov
with the second moment of `ρ_t` bounds the tail; the fourth moments differ by at most `4A⁴ d_BL` plus the tails beyond `A`
(the tail of `π_t` from Lemma 22.6, that of `ρ_t` from its eighth moment).
-/

@[expose] public section

open MeasureTheory

namespace QD.Critical

open QD.Lib.MomentCutoff

theorem final_bound {π ρ : Measure R3} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] {R A m C₀ C₂ C₈ τ : ℝ}
    (hR : 2 ≤ R) (hA : 1 ≤ A)
    (hpart : dBL π ρ ≤ C₀ * R⁻¹ + 2 * (ρ {x | 2 * R < ‖x‖}).toReal + C₀ * R ^ 6 * m)
    (h2 : Integrable (fun x : R3 => ‖x‖ ^ (2 : ℝ)) ρ) (h2b : ∫ x, ‖x‖ ^ (2 : ℝ) ∂ρ ≤ C₂)
    (h8 : Integrable (fun x : R3 => ‖x‖ ^ (8 : ℝ)) ρ) (h8b : ∫ x, ‖x‖ ^ (8 : ℝ) ∂ρ ≤ C₈)
    (hπ4 : Integrable (fun x : R3 => ‖x‖ ^ 4) π) (hρ4 : Integrable (fun x : R3 => ‖x‖ ^ 4) ρ)
    (htail : ∫ x in {y : R3 | A < ‖y‖}, ‖x‖ ^ 4 ∂π ≤ τ) :
    dBL π ρ + |∫ x, ‖x‖ ^ 4 ∂π - ∫ x, ‖x‖ ^ 4 ∂ρ| ≤
      (1 + 4 * A ^ 4) * (C₀ * R⁻¹ + 2 * (C₂ / (2 * R) ^ (2 : ℝ)) + C₀ * R ^ 6 * m) + τ + A ^ (-4 : ℝ) * C₈ := by
  have hR0 : 0 < 2 * R := by linarith
  have hmk := measure_norm_gt_le (μ := ρ) (by norm_num : (0 : ℝ) < 2) hR0 h2
  have hmk' : (ρ {x | 2 * R < ‖x‖}).toReal ≤ C₂ / (2 * R) ^ (2 : ℝ) :=
    hmk.trans (div_le_div_of_nonneg_right h2b (Real.rpow_nonneg hR0.le _))
  set D₀ := C₀ * R⁻¹ + 2 * (C₂ / (2 * R) ^ (2 : ℝ)) + C₀ * R ^ 6 * m
  have hd : dBL π ρ ≤ D₀ := by
    refine hpart.trans ?_
    simp only [D₀]
    linarith
  have h4 := abs_integral_pow_four_sub_le hA hπ4 hρ4
  have hρt := setIntegral_pow_four_le (μ := ρ) (A := A) (by norm_num : (4 : ℝ) ≤ 8) (by linarith) h8
  have hρt' : ∫ x in {y : R3 | A < ‖y‖}, ‖x‖ ^ 4 ∂ρ ≤ A ^ (-4 : ℝ) * C₈ := by
    have he : (4 : ℝ) - 8 = -4 := by norm_num
    rw [he] at hρt
    exact hρt.trans (mul_le_mul_of_nonneg_left h8b (Real.rpow_nonneg (by linarith) _))
  have hA4 : 0 ≤ 4 * A ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hd hA4
  linarith

end QD.Critical
