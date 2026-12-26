module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 13.14: the conditions "for sufficiently large `Θ`"
-/

@[expose] public section

open Filter Real Topology

namespace QD.M8Corner

lemma eventually_mul_rpow_le (C : ℝ) {a δ : ℝ} (ha : a < 0) (hδ : 0 < δ) : ∀ᶠ Θ : ℝ in atTop, C * Θ ^ a ≤ δ := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 ha)).const_mul C
  rw [neg_neg, mul_zero] at h
  exact h.eventually_le_const hδ

lemma eventually_mul_rpow_mul_exp_le (C a : ℝ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ Θ : ℝ in atTop, C * (Θ ^ a * exp (-b * Θ)) ≤ δ := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).const_mul C
  rw [mul_zero] at h
  exact h.eventually_le_const hδ

lemma eventually_mul_rpow_mul_stretched_le (C a : ℝ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ Θ : ℝ in atTop, C * (Θ ^ a * exp (-b * Θ ^ (0.98 : ℝ))) ≤ δ := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / 0.98) b hb).comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.98))).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hδ, eventually_ge_atTop (0 : ℝ)] with Θ h1 h2
  rwa [Function.comp_apply, ← rpow_mul h2, mul_div_cancel₀ _ (by norm_num : (0.98 : ℝ) ≠ 0)] at h1

lemma eventually_log_le (C : ℝ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : ∀ᶠ Θ : ℝ in atTop, C * log Θ ≤ δ * Θ ^ a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound hδ
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with Θ h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith) _)] at h1
  exact (le_abs_self _).trans h1

/-- The inequalities in `Θ` used in the proof. -/
structure LargeFacts (ctr Ctr Cη CD D Θ : ℝ) : Prop where
  one_le : 1 ≤ Θ
  clip : Θ ^ (0.003 : ℝ) * Ctr * Θ ^ (-(1 / 2 : ℝ)) ≤ ctr ^ 2 / 16
  piv : Θ ^ (0.003 : ℝ) ≤ ctr ^ 2 / (16 * Ctr) * Θ ^ (0.8 : ℝ)
  coef : 3 * Θ ^ (0.003 : ℝ) * (Θ ^ 6)⁻¹ ≤ 1 / 16
  sum1 : 2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * exp (Cη * Θ)) * exp (-(2 * (11 + 2 * Cη) * Θ)) ≤ 1 / 16
  sum2 : 2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * (4 * Θ)) * exp (-(0.2 * Θ ^ (0.98 : ℝ))) ≤ 1 / 16
  anti : 2 * (Θ ^ 10)⁻¹ / √(ctr / (5 * Θ)) ≤ 1 / 16
  bal : Θ ^ (3.2 : ℝ) * ((Θ ^ 20)⁻¹ * Θ ^ 8 + 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2) ≤ 1 / 4
  cut : 0.4 * Θ ^ (0.98 : ℝ) ≤ (11 + 2 * Cη) * Θ
  drop : 10 * log Θ + CD * Θ ^ (0.95 : ℝ) < 0.4 * Θ ^ (0.98 : ℝ)
  lists : 3.2 * log Θ * Θ ^ (0.003 : ℝ) ≤ Θ
  side : Θ ^ (0.8 : ℝ) + Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (0.9 : ℝ)
  small : Θ ^ (0.003 : ℝ) + 1 ≤ Θ ^ (0.8 : ℝ)
  tail : 6 * exp Θ * exp (-((D + 5) * Θ)) ≤ exp (-(D * Θ))

lemma eventually_clip {ctr Ctr : ℝ} (hctr : 0 < ctr) (hCtr : 0 < Ctr) :
    ∀ᶠ Θ : ℝ in atTop, Θ ^ (0.003 : ℝ) * Ctr * Θ ^ (-(1 / 2 : ℝ)) ≤ ctr ^ 2 / 16 ∧
      Θ ^ (0.003 : ℝ) ≤ ctr ^ 2 / (16 * Ctr) * Θ ^ (0.8 : ℝ) := by
  filter_upwards [eventually_mul_rpow_le Ctr (a := -0.497) (by norm_num) (show 0 < ctr ^ 2 / 16 by positivity),
    eventually_mul_rpow_le 1 (a := -0.797) (by norm_num) (show 0 < ctr ^ 2 / (16 * Ctr) by positivity),
    eventually_gt_atTop (0 : ℝ)] with Θ h1 h2 h0
  constructor
  · have e : Θ ^ (-0.497 : ℝ) = Θ ^ (0.003 : ℝ) * Θ ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_add h0]
      norm_num
    calc Θ ^ (0.003 : ℝ) * Ctr * Θ ^ (-(1 / 2 : ℝ)) = Ctr * Θ ^ (-0.497 : ℝ) := by
          rw [e]
          ring
      _ ≤ _ := h1
  · have e : Θ ^ (0.003 : ℝ) = Θ ^ (-0.797 : ℝ) * Θ ^ (0.8 : ℝ) := by
      rw [← rpow_add h0]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (by simpa using h2) (rpow_nonneg h0.le _)

lemma eventually_coef_anti {ctr : ℝ} (hctr : 0 < ctr) :
    ∀ᶠ Θ : ℝ in atTop, 3 * Θ ^ (0.003 : ℝ) * (Θ ^ 6)⁻¹ ≤ 1 / 16 ∧
      2 * (Θ ^ 10)⁻¹ / √(ctr / (5 * Θ)) ≤ 1 / 16 := by
  filter_upwards [eventually_mul_rpow_le 3 (a := -5.997) (by norm_num) (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_mul_rpow_le (2 / √(ctr / 5)) (a := -9.5) (by norm_num) (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with Θ h1 h2 h0
  constructor
  · have e : Θ ^ (-5.997 : ℝ) = Θ ^ (0.003 : ℝ) * (Θ ^ 6)⁻¹ := by
      rw [← rpow_natCast, ← rpow_neg h0.le, ← rpow_add h0]
      norm_num
    rw [mul_assoc, ← e]
    exact h1
  · have e : √(ctr / (5 * Θ)) = √(ctr / 5) * Θ ^ (-(1 / 2) : ℝ) := by
      rw [rpow_neg h0.le, ← sqrt_eq_rpow, ← sqrt_inv, ← sqrt_mul (by positivity)]
      congr 1
      field_simp
    have e2 : Θ ^ (-9.5 : ℝ) = (Θ ^ 10)⁻¹ / Θ ^ (-(1 / 2) : ℝ) := by
      rw [← rpow_natCast, ← rpow_neg h0.le, ← rpow_sub h0]
      norm_num
    refine le_of_eq_of_le ?_ h2
    rw [e, e2]
    field_simp

lemma eventually_sums (Cη : ℝ) (hCη : 0 < Cη) :
    ∀ᶠ Θ : ℝ in atTop,
      2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * exp (Cη * Θ)) * exp (-(2 * (11 + 2 * Cη) * Θ)) ≤ 1 / 16 ∧
      2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * (4 * Θ)) * exp (-(0.2 * Θ ^ (0.98 : ℝ))) ≤ 1 / 16 := by
  filter_upwards [eventually_mul_rpow_mul_exp_le 4 22.2 (b := 22) (by norm_num) (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_mul_rpow_mul_stretched_le 16 23.2 (b := 0.2) (by norm_num) (show (0 : ℝ) < 1 / 16 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with Θ h1 h2 h0
  have hΘ : 0 < Θ := by linarith
  have h19 : 1 + Θ ^ 19 ≤ 2 * Θ ^ 19 := by
    have := one_le_pow₀ (n := 19) h0
    linarith
  constructor
  · have e1 : Θ ^ (22.2 : ℝ) = Θ ^ 19 * Θ ^ (3.2 : ℝ) := by
      rw [← rpow_natCast, ← rpow_add hΘ]
      norm_num
    have e2 : exp (Cη * Θ) * exp (-(2 * (11 + 2 * Cη) * Θ)) ≤ exp (-22 * Θ) := by
      rw [← exp_add, exp_le_exp]
      nlinarith [mul_pos hCη hΘ]
    refine le_trans ?_ h1
    rw [e1]
    calc 2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * exp (Cη * Θ)) * exp (-(2 * (11 + 2 * Cη) * Θ))
        = 2 * (1 + Θ ^ 19) * Θ ^ (3.2 : ℝ) * (exp (Cη * Θ) * exp (-(2 * (11 + 2 * Cη) * Θ))) := by ring
      _ ≤ 2 * (2 * Θ ^ 19) * Θ ^ (3.2 : ℝ) * exp (-22 * Θ) := by gcongr
      _ = 4 * (Θ ^ 19 * Θ ^ (3.2 : ℝ) * exp (-22 * Θ)) := by ring
  · have e1 : Θ ^ (23.2 : ℝ) = Θ ^ 19 * Θ ^ (3.2 : ℝ) * Θ := by
      rw [← rpow_natCast, ← rpow_add hΘ, ← rpow_add_one hΘ.ne']
      norm_num
    refine le_trans ?_ h2
    rw [e1, neg_mul]
    calc 2 * (1 + Θ ^ 19) * (Θ ^ (3.2 : ℝ) * (4 * Θ)) * exp (-(0.2 * Θ ^ (0.98 : ℝ)))
        ≤ 2 * (2 * Θ ^ 19) * (Θ ^ (3.2 : ℝ) * (4 * Θ)) * exp (-(0.2 * Θ ^ (0.98 : ℝ))) := by gcongr
      _ = 16 * (Θ ^ 19 * Θ ^ (3.2 : ℝ) * Θ * exp (-(0.2 * Θ ^ (0.98 : ℝ)))) := by ring

lemma eventually_bal : ∀ᶠ Θ : ℝ in atTop,
    Θ ^ (3.2 : ℝ) * ((Θ ^ 20)⁻¹ * Θ ^ 8 + 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2) ≤ 1 / 4 := by
  filter_upwards [eventually_mul_rpow_le 3 (a := -8.8) (by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with Θ h1 h0
  have hΘ : 0 < Θ := by linarith
  have h2 : (Θ ^ 20)⁻¹ * Θ ^ 8 = (Θ ^ 12)⁻¹ := by
    have := hΘ.ne'
    field_simp
  have h3 : 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2 ≤ 2 * (Θ ^ 12)⁻¹ := by
    have h4 : Θ ^ (0.001 : ℝ) ≤ Θ ^ 4 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le h0 (by norm_num)
    have e : 2 * (Θ ^ 12)⁻¹ = 2 * Θ ^ 4 / (Θ ^ 8) ^ 2 := by
      have := hΘ.ne'
      field_simp
    rw [e]
    gcongr
  have e : Θ ^ (-8.8 : ℝ) = Θ ^ (3.2 : ℝ) * (Θ ^ 12)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg hΘ.le, ← rpow_add hΘ]
    norm_num
  refine le_trans ?_ h1
  rw [e, h2]
  calc Θ ^ (3.2 : ℝ) * ((Θ ^ 12)⁻¹ + 2 * Θ ^ (0.001 : ℝ) / (Θ ^ 8) ^ 2)
      ≤ Θ ^ (3.2 : ℝ) * ((Θ ^ 12)⁻¹ + 2 * (Θ ^ 12)⁻¹) := by gcongr
    _ = 3 * (Θ ^ (3.2 : ℝ) * (Θ ^ 12)⁻¹) := by ring

lemma eventually_logs (CD Cη : ℝ) (hCη : 0 < Cη) : ∀ᶠ Θ : ℝ in atTop,
    0.4 * Θ ^ (0.98 : ℝ) ≤ (11 + 2 * Cη) * Θ ∧
    10 * log Θ + CD * Θ ^ (0.95 : ℝ) < 0.4 * Θ ^ (0.98 : ℝ) ∧
    3.2 * log Θ * Θ ^ (0.003 : ℝ) ≤ Θ := by
  filter_upwards [eventually_log_le 10 (a := 0.98) (by norm_num) (show (0 : ℝ) < 0.1 by norm_num),
    eventually_mul_rpow_le CD (a := -0.03) (by norm_num) (show (0 : ℝ) < 0.1 by norm_num),
    eventually_log_le 3.2 (a := 0.9) (by norm_num) (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with Θ h1 h2 h3 h0
  have hΘ : 0 < Θ := by linarith
  have h98 : 0 < Θ ^ (0.98 : ℝ) := rpow_pos_of_pos hΘ _
  refine ⟨?_, ?_, ?_⟩
  · have h4 : Θ ^ (0.98 : ℝ) ≤ Θ := by
      conv_rhs => rw [← rpow_one Θ]
      exact rpow_le_rpow_of_exponent_le h0 (by norm_num)
    have := mul_pos hCη hΘ
    nlinarith
  · have e : Θ ^ (0.95 : ℝ) = Θ ^ (-0.03 : ℝ) * Θ ^ (0.98 : ℝ) := by
      rw [← rpow_add hΘ]
      norm_num
    have h5 : CD * Θ ^ (0.95 : ℝ) ≤ 0.1 * Θ ^ (0.98 : ℝ) := by
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 h98.le
    linarith
  · have h4 : Θ ^ (0.9 : ℝ) * Θ ^ (0.003 : ℝ) ≤ Θ := by
      rw [← rpow_add hΘ]
      conv_rhs => rw [← rpow_one Θ]
      exact rpow_le_rpow_of_exponent_le h0 (by norm_num)
    rw [one_mul] at h3
    exact (mul_le_mul_of_nonneg_right h3 (rpow_nonneg hΘ.le _)).trans h4

lemma eventually_sides (D : ℝ) : ∀ᶠ Θ : ℝ in atTop,
    Θ ^ (0.8 : ℝ) + Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (0.9 : ℝ) ∧ Θ ^ (0.003 : ℝ) + 1 ≤ Θ ^ (0.8 : ℝ) ∧
      6 * exp Θ * exp (-((D + 5) * Θ)) ≤ exp (-(D * Θ)) := by
  filter_upwards [eventually_mul_rpow_le 2 (a := -0.1) (by norm_num) (show (0 : ℝ) < 1 by norm_num),
    eventually_mul_rpow_le 2 (a := -0.797) (by norm_num) (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with Θ h1 h2 h0
  have hΘ : 0 < Θ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h3 : Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (0.8 : ℝ) := rpow_le_rpow_of_exponent_le h0 (by norm_num)
    have e : Θ ^ (0.8 : ℝ) = Θ ^ (-0.1 : ℝ) * Θ ^ (0.9 : ℝ) := by
      rw [← rpow_add hΘ]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hΘ.le (0.9 : ℝ))
    rw [mul_assoc, ← e, one_mul] at h4
    linarith
  · have h3 : (1 : ℝ) ≤ Θ ^ (0.003 : ℝ) := one_le_rpow h0 (by norm_num)
    have e : Θ ^ (0.003 : ℝ) = Θ ^ (-0.797 : ℝ) * Θ ^ (0.8 : ℝ) := by
      rw [← rpow_add hΘ]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right h2 (rpow_nonneg hΘ.le (0.8 : ℝ))
    rw [mul_assoc, ← e, one_mul] at h4
    linarith
  · have h6 : (6 : ℝ) ≤ exp (4 * Θ) := by
      have h7 : (6 : ℝ) ≤ exp 4 := by
        have h8 : exp 4 = exp 1 ^ 4 := by
          rw [← exp_nat_mul]
          norm_num
        rw [h8]
        have := exp_one_gt_d9
        calc (6 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      exact h7.trans (exp_le_exp.2 (by linarith))
    calc 6 * exp Θ * exp (-((D + 5) * Θ)) ≤ exp (4 * Θ) * exp Θ * exp (-((D + 5) * Θ)) := by gcongr
      _ = exp (-(D * Θ)) := by
        rw [← exp_add, ← exp_add]
        ring_nf

lemma eventually_largeFacts {ctr Ctr Cη : ℝ} (hctr : 0 < ctr) (hCtr : 0 < Ctr) (hCη : 0 < Cη) (CD D : ℝ) :
    ∀ᶠ Θ : ℝ in atTop, LargeFacts ctr Ctr Cη CD D Θ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_clip hctr hCtr, eventually_coef_anti hctr,
    eventually_sums Cη hCη, eventually_bal, eventually_logs CD Cη hCη, eventually_sides D]
    with Θ h0 h1 h2 h3 h4 h5 h6
  exact ⟨h0, h1.1, h1.2, h2.1, h3.1, h3.2, h2.2, h4, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2⟩

end QD.M8Corner
