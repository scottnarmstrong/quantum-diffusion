module

public import QD.Lib.BulkInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 14.22: a negative constant `C_𝖾`

The statement quantifies over every `C_𝖾`, while the inputs Lemma 14.20 and `M9EventClaim` assume `0 ≤ C_𝖾`. At the levels `j ≤ 1`
the bound `𝖾_{j-1}` does not involve `C_𝖾`. At the levels `j ≥ 2` and `C_𝖾 < 0` the event's coefficient is negative for large `M`,
so the event, whose coefficient is nonnegative, is empty.
-/

@[expose] public section

open Filter

namespace QD.M9Realrelative

/-- `𝖾_j` does not change when `C_𝖾` is replaced by its positive part, if `C_𝖾` is nonnegative or `j = 0`. -/
lemma errorBoundE_max_zero {M : ℕ} {B Ce γ₃ : ℝ} {i : ℕ} (h : 0 ≤ Ce ∨ i = 0) :
    errorBoundE M B (max Ce 0) γ₃ i = errorBoundE M B Ce γ₃ i := by
  rcases h with h | rfl
  · rw [max_eq_left h]
  · simp [errorBoundE]

/-- For `C_𝖾 < 0` the coefficient of (14.37) is negative at every level `j ≥ 2`, once `M` is large. -/
lemma eventually_supported_neg {B γ₃ Ce Cev : ℝ} (hB : 1 ≤ B) (hCe : Ce < 0) (hCev : 0 ≤ Cev) :
    ∀ᶠ M : ℕ in atTop, ∀ j, 2 ≤ j → ∀ Jm J : ℝ, Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ Jm →
      Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J →
      errorBoundE M B Ce γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) < 0 := by
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hc : 0 < -Ce * B ^ (-(0.47 : ℝ)) := mul_pos (neg_pos.2 hCe) (Real.rpow_pos_of_pos hB0 _)
  have h1 := tendsto_rpow_neg_atTop (y := 0.46 / 0.9 - 0.47) (by norm_num)
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0.47 0.1 (by norm_num)
  have h3 := (h1.const_mul 2).add (h2.const_mul (2 * Cev))
  rw [mul_zero, mul_zero, add_zero] at h3
  have hx : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (h3.eventually_lt_const hc), hx.eventually_gt_atTop 0] with M hM hx0 j hj Jm J hJm hJ
  have eL : Numbers.lengthExp = 0.9 := by unfold Numbers.lengthExp; rfl
  have eI : Numbers.initialErrorExp = 0.46 := by unfold Numbers.initialErrorExp; rfl
  have eG : Numbers.gluingIncrementExp = 0.47 := by unfold Numbers.gluingIncrementExp; rfl
  have ha : (M : ℝ) ^ (-(0.46 : ℝ)) = ((M : ℝ) ^ (0.9 : ℝ)) ^ (-(0.46 / 0.9 : ℝ)) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  set x : ℝ := (M : ℝ) ^ (0.9 : ℝ) with hxdef
  rw [eL, ← hxdef] at hJm hJ
  have hxi : x ^ (0.47 : ℝ) * x ^ (-(0.47 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
  have hxs : x ^ (-(0.46 / 0.9 : ℝ)) = x ^ (-(0.46 / 0.9 - 0.47 : ℝ)) * x ^ (-(0.47 : ℝ)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hxp : 0 < x ^ (-(0.47 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  -- the negative term dominates
  have hkey : 2 * x ^ (-(0.46 / 0.9 : ℝ)) + 2 * Cev * Real.exp (-0.1 * x) < -Ce * B ^ (-(0.47 : ℝ)) * x ^ (-(0.47 : ℝ)) := by
    have h := mul_lt_mul_of_pos_right hM hxp
    have e : (2 * x ^ (-(0.46 / 0.9 - 0.47 : ℝ)) + 2 * Cev * (x ^ (0.47 : ℝ) * Real.exp (-0.1 * x))) *
        x ^ (-(0.47 : ℝ)) = 2 * x ^ (-(0.46 / 0.9 : ℝ)) + 2 * Cev * Real.exp (-0.1 * x) := by
      rw [hxs]
      linear_combination (2 * Cev * Real.exp (-0.1 * x)) * hxi
    rwa [e] at h
  -- the first summand
  have hsum : B ^ (-(0.47 : ℝ)) * x ^ (-(0.47 : ℝ)) ≤ ∑ i ∈ Finset.range (j - 1),
      (Real.log (lengthJ M B (i + 1)) ^ (-Numbers.gluingIncrementExp) + lengthJ M B (i + 1) ^ (-γ₃)) := by
    have hpos : ∀ i, 1 ≤ lengthJ M B i := fun i =>
      le_trans (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)) (QD.Lib.BulkInterval.lengthJ_zero_le hB i)
    have e1 : lengthJ M B 1 = Real.exp x ^ B := by
      change Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ B = _
      rw [eL]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hpos _)) _)
      (Real.rpow_nonneg (le_trans zero_le_one (hpos _)) _)) (Finset.mem_range.2 (show 0 < j - 1 by omega)))
    rw [zero_add, e1, Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.mul_rpow hB0.le hx0.le, eG]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) _)
  have hJm' : Jm ^ (-0.1 : ℝ) ≤ Real.exp (-0.1 * x) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hJm (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul, mul_comm]
  have hJ' : J ^ (-0.2 : ℝ) ≤ Real.exp (-0.1 * x) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hJ (by norm_num)).trans ?_
    rw [← Real.exp_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hC := mul_le_mul_of_nonneg_left (add_le_add hJm' hJ') hCev
  have hS := mul_le_mul_of_nonpos_left hsum hCe.le
  rw [errorBoundE, eI, ha]
  nlinarith

end QD.M9Realrelative
