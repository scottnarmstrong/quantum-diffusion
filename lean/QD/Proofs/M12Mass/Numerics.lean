module

public import QD.Defs.M10.Coupling
public import QD.Defs.M11.Cube
public import QD.Lib.LengthLarge
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 17.5: the conditions "for large `M`"

Every inequality between powers of `J = J_j ≥ exp(M^{0.9})` and of `M` used in the proof.
-/

@[expose] public section

open Filter

namespace QD.M12Mass

/-- The cut error of Proposition 15.1 on the auxiliary cube is at most `J^{-1/4}`. -/
lemma eventually_cut (Cc cc CD : ℝ) (hCc : 0 ≤ Cc) (hcc : 0 < cc) : ∀ᶠ J : ℝ in atTop, ∀ M : ℕ, 1 ≤ M →
    Cc * (⌈J ^ (100 : ℝ)⌉₊ : ℝ) ^ 4 * cutBound CD ⌈J ^ (100 : ℝ)⌉₊ M * (J ^ (-12 : ℝ)) ^ (-2 : ℤ) *
      Real.exp (-(cc * (J ^ (100 : ℝ) / 4) * J ^ (-12 : ℝ) / cutBound CD ⌈J ^ (100 : ℝ)⌉₊ M)) ≤
    J ^ (-(1 / 4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop Cc,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (103 * |CD|) one_pos,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2000 / cc) (show (0 : ℝ) < 87 by norm_num)]
    with J hJ3 hJC hlog1 hlog2 M hM
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set n := ⌈J ^ (100 : ℝ)⌉₊ with hn
  have e100 : J ^ (100 : ℝ) = J ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have e12 : J ^ (-12 : ℝ) = (J ^ (12 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hJ0.le, ← Real.rpow_natCast]
    norm_num
  have hn100 : J ^ (100 : ℕ) ≤ n := e100 ▸ Nat.le_ceil _
  have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ hJ1).trans hn100
  have hn101 : (n : ℝ) ≤ J ^ (101 : ℕ) := by
    have h1 : (n : ℝ) ≤ J ^ (100 : ℕ) + 1 := e100 ▸ (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
    have h2 : (1 : ℝ) ≤ J ^ (100 : ℕ) := one_le_pow₀ hJ1
    have h3 : 2 * J ^ (100 : ℕ) ≤ J * J ^ (100 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [pow_succ' J 100]
    linarith
  set bn := cutBound CD n M with hbn
  rcases le_or_gt bn 0 with hb | hb
  · refine le_trans ?_ (Real.rpow_nonneg hJ0.le _)
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ?_) (Real.exp_pos _).le
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCc (by positivity)) hb
    · exact zpow_nonneg (Real.rpow_nonneg hJ0.le _) _
  have hlogJ : 1 ≤ Real.log J := by
    rw [Real.le_log_iff_exp_le hJ0]
    exact Real.exp_one_lt_three.le.trans hJ3
  have hbJ : bn ≤ J := by
    have hL0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hL : Real.log n ≤ 101 * Real.log J := by
      refine (Real.log_le_log (by linarith) hn101).trans_eq ?_
      rw [Real.log_pow]
      norm_num
    have hdiv : Real.log n / M ≤ Real.log n := div_le_self hL0 (by exact_mod_cast hM)
    have hsq : √(Real.log n / M) ≤ 1 + Real.log n := by
      refine (Real.sqrt_le_sqrt hdiv).trans ?_
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h1 : bn ≤ |CD| * (103 * Real.log J) := by
      rw [hbn, cutBound]
      refine (mul_le_mul_of_nonneg_right (le_abs_self CD) (by positivity)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      linarith
    rw [Real.rpow_one] at hlog1
    linarith
  have hexp : Real.exp (-(cc * (J ^ (100 : ℝ) / 4) * J ^ (-12 : ℝ) / bn)) ≤ (J ^ (500 : ℕ))⁻¹ := by
    have h87 : J ^ (87 : ℝ) = J ^ (87 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    have h1 : 500 * Real.log J ≤ cc / 4 * J ^ (87 : ℕ) := by
      rw [h87] at hlog2
      have k := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ cc / 4 by positivity)
      refine le_trans (le_of_eq ?_) k
      field_simp
      ring
    have h2 : cc / 4 * J ^ (87 : ℕ) ≤ cc * (J ^ (100 : ℝ) / 4) * J ^ (-12 : ℝ) / bn := by
      have e : cc * (J ^ (100 : ℝ) / 4) * J ^ (-12 : ℝ) = cc / 4 * J ^ (87 : ℕ) * J := by
        rw [e100, e12, show (100 : ℕ) = 87 + 1 + 12 from rfl, pow_add, pow_add, pow_one]
        field_simp
      rw [le_div_iff₀ hb, e]
      exact mul_le_mul_of_nonneg_left hbJ (by positivity)
    have e : (J ^ (500 : ℕ))⁻¹ = Real.exp (-(500 * Real.log J)) := by
      rw [Real.exp_neg, show (500 : ℝ) = ((500 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hJ0]
    rw [e]
    exact Real.exp_le_exp.2 (neg_le_neg (h1.trans h2))
  have eη : (J ^ (-12 : ℝ)) ^ (-2 : ℤ) = J ^ (24 : ℕ) := by
    rw [e12, zpow_neg, inv_zpow, inv_inv, ← zpow_natCast, ← zpow_mul, ← zpow_natCast]
    norm_num
  have hn4 : (n : ℝ) ^ 4 ≤ J ^ (404 : ℕ) := by
    refine (pow_le_pow_left₀ (by linarith) hn101 4).trans_eq ?_
    rw [← pow_mul]
  rw [eη]
  have h1 : Cc * (n : ℝ) ^ 4 * bn * J ^ (24 : ℕ) * Real.exp (-(cc * (J ^ (100 : ℝ) / 4) * J ^ (-12 : ℝ) / bn)) ≤
      J * J ^ (404 : ℕ) * J * J ^ (24 : ℕ) * (J ^ (500 : ℕ))⁻¹ := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) hexp (Real.exp_pos _).le (by positivity)
    exact mul_le_mul (mul_le_mul hJC hn4 (by positivity) hJ0.le) hbJ hb.le (by positivity)
  refine h1.trans ?_
  have e2 : J * J ^ (404 : ℕ) * J * J ^ (24 : ℕ) * (J ^ (500 : ℕ))⁻¹ = (J ^ (70 : ℕ))⁻¹ := by
    rw [show (500 : ℕ) = 1 + 404 + 1 + 24 + 70 from rfl, pow_add, pow_add, pow_add, pow_add, pow_one]
    field_simp
  rw [e2, Real.rpow_neg hJ0.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hJ0 _) ?_
  refine (Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 / 4 : ℝ) ≤ (70 : ℕ) by norm_num)).trans_eq ?_
  rw [Real.rpow_natCast]

/-- The conditions on `J` alone. -/
lemma eventually_J (h₀ Jfl ν₀ : ℝ) (hν₀ : 0 < ν₀) : ∀ᶠ J : ℝ in atTop, h₀ ≤ J ∧ Jfl ≤ J ∧ 3 ≤ J ∧
    101 * Real.log J ≤ J ^ ν₀ ∧ Real.log J ≤ J ^ (0.00003 : ℝ) ∧
    ((2 * ellOf J + 1 : ℕ) : ℝ) ^ 3 ≤ J ^ (2 : ℝ) := by
  have h06 : ∀ᶠ J : ℝ in atTop, (3 : ℝ) ≤ J ^ (0.6 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 3
  have h02 : ∀ᶠ J : ℝ in atTop, (27 : ℝ) ≤ J ^ (0.2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 27
  filter_upwards [eventually_ge_atTop h₀, eventually_ge_atTop Jfl, eventually_ge_atTop 3,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 101 hν₀,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 1 (show (0 : ℝ) < 0.00003 by norm_num), h06, h02]
    with J h1 h2 h3 h4 h5 h6 h7
  rw [one_mul] at h5
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have hJ0 : 0 < J := by linarith
  have hℓ : (ellOf J : ℝ) ≤ J ^ (0.6 : ℝ) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)).le
  have hb : ((2 * ellOf J + 1 : ℕ) : ℝ) ≤ 3 * J ^ (0.6 : ℝ) := by
    push_cast
    linarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 3).trans ?_
  have e : (J ^ (0.6 : ℝ)) ^ 3 = J ^ (1.8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have e2 : J ^ (2 : ℝ) = J ^ (1.8 : ℝ) * J ^ (0.2 : ℝ) := by
    rw [← Real.rpow_add hJ0]
    norm_num
  rw [mul_pow, e, e2, mul_comm (J ^ (1.8 : ℝ))]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h7) (Real.rpow_nonneg hJ0.le _)

/-- The conditions on `M` alone: the clipping radius and the initial error. -/
lemma eventually_M {v0 CG μ₀ : ℝ} (hv0 : 0 < v0) (hμ₀ : 0 < μ₀) : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧
    0 ≤ massClipRadius M ∧ massClipRadius M ≤ 1 ∧ 2 * (M : ℝ) ^ (-(0.45 : ℝ)) / v0 ≤ massClipRadius M ∧
    CG * (M : ℝ) ^ (-(0.41 : ℝ)) + CG * (M : ℝ) ^ (-(0.43 : ℝ)) ≤ μ₀ := by
  have hsmall : ∀ a : ℝ, 0 < a → Tendsto (fun M : ℕ => (M : ℝ) ^ (-a)) atTop (nhds 0) := fun a ha =>
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun M : ℕ => massClipRadius M) atTop (nhds 0) := by
    have k : Tendsto (fun x : ℝ => x ^ (-(0.40 : ℝ)) * Real.log (Real.exp 1 * x)) atTop (nhds 0) := by
      have k1 : Tendsto (fun x : ℝ => x ^ (-(0.40 : ℝ)) + Real.log x / x ^ (0.40 : ℝ)) atTop (nhds (0 + 0)) :=
        (tendsto_rpow_neg_atTop (by norm_num)).add
          ((isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero)
      rw [add_zero] at k1
      refine k1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.log_mul (Real.exp_ne_zero _) hx.ne', Real.log_exp, Real.rpow_neg hx.le]
      ring
    exact k.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun M : ℕ => CG * (M : ℝ) ^ (-(0.41 : ℝ)) + CG * (M : ℝ) ^ (-(0.43 : ℝ))) atTop (nhds 0) := by
    have k := ((hsmall 0.41 (by norm_num)).const_mul CG).add ((hsmall 0.43 (by norm_num)).const_mul CG)
    simpa only [mul_zero, add_zero] using k
  filter_upwards [eventually_ge_atTop 1, h1.eventually_le_const one_pos, h2.eventually_le_const hμ₀,
    (hsmall 0.05 (by norm_num)).eventually_le_const (half_pos hv0)] with M hM hρ1 hμ h05
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlog : 1 ≤ Real.log (Real.exp 1 * M) := by
    rw [Real.log_mul (Real.exp_ne_zero _) hM0.ne', Real.log_exp]
    linarith [Real.log_nonneg hM1]
  have h40 : (0 : ℝ) < (M : ℝ) ^ (-(0.40 : ℝ)) := Real.rpow_pos_of_pos hM0 _
  refine ⟨hM, mul_nonneg h40.le (by linarith), hρ1, ?_, hμ⟩
  have e : (M : ℝ) ^ (-(0.45 : ℝ)) = (M : ℝ) ^ (-(0.40 : ℝ)) * (M : ℝ) ^ (-(0.05 : ℝ)) := by
    rw [← Real.rpow_add hM0]
    norm_num
  rw [div_le_iff₀ hv0, e]
  have h3 : (M : ℝ) ^ (-(0.40 : ℝ)) ≤ massClipRadius M := le_mul_of_one_le_right h40.le hlog
  have h4 : 2 * (M : ℝ) ^ (-(0.05 : ℝ)) ≤ v0 := by linarith
  calc 2 * ((M : ℝ) ^ (-(0.40 : ℝ)) * (M : ℝ) ^ (-(0.05 : ℝ)))
      = (M : ℝ) ^ (-(0.40 : ℝ)) * (2 * (M : ℝ) ^ (-(0.05 : ℝ))) := by ring
    _ ≤ massClipRadius M * v0 := mul_le_mul h3 h4 (mul_nonneg (by norm_num) (Real.rpow_nonneg hM0.le _))
        (h40.le.trans h3)

end QD.M12Mass
