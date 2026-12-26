module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 21.1, steps 3-4: the scalar chain

With the weight `w = |f̂|²` (`∫ w = s_F`, `∫ w|s| = s_{F1}`) and `Y(t') = ⟪ψ₁, Υ(t')ψ₂⟫`:
`δY(t) = (δ/s_F)∫ w(s) Y(t)`; replace `Y(t)` by `Y(t - s/(r²δ'))` (increments for `|s| ≤ R`, the bound `|Y| ≤ Y_b` and
`∫_{|s|>R} w ≤ s_{F1}/R` beyond); Proposition 20.2 turns the average into `(2π∫f²/s_F) ∫ lhs dν`; replace `U` by `W` (error
`ε_C`);
`∫ lhs_W dν = (δ'∫f²)⁻¹ ∫ G`; step 2 gives `∫ G ≈ (δ' s_F/(2π²)) ∫ Q` (error `ε_S`). The constants cancel to `1/π`.
-/

@[expose] public section

open MeasureTheory Complex

namespace QD.Blocks

lemma chain_bound {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hwi : Integrable w) (hws : Integrable fun s => w s * |s|)
    {sF sF1 : ℝ} (hsF : sF = ∫ s, w s) (hsF0 : 0 < sF) (hsF1 : sF1 = ∫ s, w s * |s|)
    {Y : ℝ → ℂ} {t κ R εi Yb δ δ' I2 εC εS : ℝ} (hR : 0 < R) (hεi : 0 ≤ εi) (hYb : 0 ≤ Yb) (hδ : 0 < δ)
    (hδ' : 0 < δ') (hI2 : 0 < I2)
    (hLw : Integrable fun s => (w s : ℂ) * Y (t - s / κ))
    (hinc : ∀ s, |s| ≤ R → ‖Y t - Y (t - s / κ)‖ ≤ εi) (hYbd : ∀ t', ‖Y t'‖ ≤ Yb)
    {Fr FrW G Q : ℂ}
    (hfreeze : Fr = ((δ / (2 * Real.pi * I2) : ℝ) : ℂ) * ∫ s, (w s : ℂ) * Y (t - s / κ))
    (hC : ‖Fr - FrW‖ ≤ εC) (hW : FrW = (((δ' * I2)⁻¹ : ℝ) : ℂ) * G)
    (hS : ‖G - ((δ' * sF / (2 * Real.pi ^ 2) : ℝ) : ℂ) * Q‖ ≤ εS) :
    ‖(δ : ℂ) * Y t - ((Real.pi : ℂ))⁻¹ * Q‖ ≤
      δ * εi + 2 * δ * Yb * sF1 / (R * sF) + 2 * Real.pi * I2 / sF * εC + 2 * Real.pi / (sF * δ') * εS := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set A : ℂ := ∫ s, (w s : ℂ) * Y (t - s / κ) with hA
  -- the time spread
  have hspread : ‖(sF : ℂ) * Y t - A‖ ≤ εi * sF + 2 * Yb * sF1 / R := by
    have hint1 : Integrable fun s => (w s : ℂ) * Y t := hwi.ofReal.mul_const _
    have e : (sF : ℂ) * Y t - A = ∫ s, ((w s : ℂ) * Y t - (w s : ℂ) * Y (t - s / κ)) := by
      rw [integral_sub hint1 hLw, integral_mul_const, hsF, integral_complex_ofReal]
    rw [e]
    have hpt : ∀ s, ‖(w s : ℂ) * Y t - (w s : ℂ) * Y (t - s / κ)‖ ≤ εi * w s + 2 * Yb / R * (w s * |s|) := by
      intro s
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 s)]
      by_cases hs : |s| ≤ R
      · have h1 := mul_le_mul_of_nonneg_left (hinc s hs) (hw0 s)
        have h2 : 0 ≤ 2 * Yb / R * (w s * |s|) := by have := hw0 s; positivity
        linarith
      · push Not at hs
        have hb : ‖Y t - Y (t - s / κ)‖ ≤ 2 * Yb := by
          refine (norm_sub_le _ _).trans ?_
          linarith [hYbd t, hYbd (t - s / κ)]
        have h1 : w s * ‖Y t - Y (t - s / κ)‖ ≤ w s * (2 * Yb) := mul_le_mul_of_nonneg_left hb (hw0 s)
        have h2 : w s * (2 * Yb) ≤ 2 * Yb / R * (w s * |s|) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hR]
          have := hw0 s
          have h4 : w s * R ≤ w s * |s| := mul_le_mul_of_nonneg_left hs.le this
          nlinarith
        have h3 : 0 ≤ εi * w s := mul_nonneg hεi (hw0 s)
        linarith
    refine (norm_integral_le_of_norm_le ((hwi.const_mul εi).add (hws.const_mul (2 * Yb / R)))
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [Pi.add_def, integral_add (hwi.const_mul εi) (hws.const_mul (2 * Yb / R)), integral_const_mul,
      integral_const_mul]
    rw [← hsF, ← hsF1]
    ring
  -- the chain of identities
  have hsFc : (sF : ℂ) ≠ 0 := by exact_mod_cast hsF0.ne'
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hδ'c : (δ' : ℂ) ≠ 0 := by exact_mod_cast hδ'.ne'
  have hI2c : (I2 : ℂ) ≠ 0 := by exact_mod_cast hI2.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have e : (δ : ℂ) * Y t - ((Real.pi : ℂ))⁻¹ * Q =
      ((δ / sF : ℝ) : ℂ) * ((sF : ℂ) * Y t - A) + ((2 * Real.pi * I2 / sF : ℝ) : ℂ) * (Fr - FrW) +
        ((2 * Real.pi / (sF * δ') : ℝ) : ℂ) * (G - ((δ' * sF / (2 * Real.pi ^ 2) : ℝ) : ℂ) * Q) := by
    rw [hW, hfreeze]
    push_cast
    field_simp
    ring
  rw [e]
  have n1 : ‖((δ / sF : ℝ) : ℂ) * ((sF : ℂ) * Y t - A)‖ ≤ δ / sF * (εi * sF + 2 * Yb * sF1 / R) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hspread (by positivity)
  have n2 : ‖((2 * Real.pi * I2 / sF : ℝ) : ℂ) * (Fr - FrW)‖ ≤ 2 * Real.pi * I2 / sF * εC := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  have n3 : ‖((2 * Real.pi / (sF * δ') : ℝ) : ℂ) * (G - ((δ' * sF / (2 * Real.pi ^ 2) : ℝ) : ℂ) * Q)‖ ≤
      2 * Real.pi / (sF * δ') * εS := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have e1 : δ / sF * (εi * sF + 2 * Yb * sF1 / R) = δ * εi + 2 * δ * Yb * sF1 / (R * sF) := by
    field_simp
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) n3).trans ?_
  linarith

end QD.Blocks
