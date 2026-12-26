module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strict comparisons of real powers for large arguments

A constant multiple of a smaller power is eventually strictly below every positive multiple of a larger power
(`eventually_const_mul_rpow_lt_mul_rpow`); in particular a constant multiple of a negative power is eventually strictly below
every positive number (`eventually_const_mul_rpow_lt`). The non-strict forms follow with `le_of_lt`.
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.RpowEventually

/-- `C x^a < ε x^b` for all large `x`, when `a < b` and `0 < ε`. -/
lemma eventually_const_mul_rpow_lt_mul_rpow (C : ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a < ε * x ^ b := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 hab)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε, eventually_gt_atTop 0] with x hx hx0
  have e : x ^ a = x ^ (-(b - a)) * x ^ b := by
    rw [← Real.rpow_add hx0]
    ring_nf
  rw [e, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hx (Real.rpow_pos_of_pos hx0 b)

/-- `C x^a < ε` for all large `x`, when `a < 0` and `0 < ε`. -/
lemma eventually_const_mul_rpow_lt (C : ℝ) {a ε : ℝ} (ha : a < 0) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop, C * x ^ a < ε := by
  filter_upwards [eventually_const_mul_rpow_lt_mul_rpow C ha hε] with x hx
  rwa [Real.rpow_zero, mul_one] at hx

end QD.Lib.RpowEventually
