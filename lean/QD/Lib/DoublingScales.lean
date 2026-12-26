module

public import QD.Defs.M1.Shifted
public import QD.Defs.M4.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Library: the doubling interval and the monotonicity of the height length

`doublingStart hIn hFin h ≤ h ≤ 2 doublingStart hIn hFin h`, and `s ↦ h(s) = (1 - s + η)^{-1/2}` is increasing. (Moved from the
proof of Lemma 8.15.)
-/

public section

namespace QD.Lib.DoublingScales

open QD.M4

/-- The doubling interval containing the current time (Definition 8.4). -/
lemma doublingStart_bounds {hIn hFin h : ℝ} (h0 : 0 < hIn) (h1 : hIn ≤ h) (h2 : h ≤ hFin) (h3 : hIn < hFin) :
    doublingStart hIn hFin h ≤ h ∧ h ≤ 2 * doublingStart hIn hFin h := by
  have hh : 0 < h := lt_of_lt_of_le h0 h1
  set x := Real.logb 2 (h / hIn) with hx
  set y := Real.logb 2 (hFin / hIn) with hy
  have hx0 : 0 ≤ x := Real.logb_nonneg one_lt_two ((one_le_div h0).2 h1)
  have hy0 : 0 < y := Real.logb_pos one_lt_two ((one_lt_div h0).2 h3)
  have hxy : x ≤ y := Real.logb_le_logb_of_le one_lt_two (div_pos hh h0) (div_le_div_of_nonneg_right h2 h0.le)
  have hpow : (2 : ℝ) ^ x = h / hIn := Real.rpow_logb two_pos (by norm_num) (div_pos hh h0)
  set m := doublingIndex hIn hFin h with hm
  have hceil : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.2 hy0
  have hmx : (m : ℝ) ≤ x := by
    refine le_trans ?_ (Nat.floor_le hx0)
    exact_mod_cast min_le_left ⌊x⌋₊ (⌈y⌉₊ - 1)
  have hxm : x ≤ (m : ℝ) + 1 := by
    rcases le_total ⌊x⌋₊ (⌈y⌉₊ - 1) with h4 | h4
    · have : m = ⌊x⌋₊ := min_eq_left h4
      rw [this]
      exact (Nat.lt_floor_add_one x).le
    · have : m = ⌈y⌉₊ - 1 := min_eq_right h4
      rw [this, Nat.cast_sub hceil, Nat.cast_one, sub_add_cancel]
      exact hxy.trans (Nat.le_ceil y)
  have hlo := Real.rpow_le_rpow_of_exponent_le one_le_two hmx
  have hhi := Real.rpow_le_rpow_of_exponent_le one_le_two hxm
  rw [Real.rpow_natCast, hpow, le_div_iff₀ h0] at hlo
  rw [Real.rpow_add_one two_ne_zero, Real.rpow_natCast, hpow, div_le_iff₀ h0] at hhi
  unfold doublingStart
  rw [← hm]
  constructor
  · linarith
  · linarith

lemma heightLength_le {s t η : ℝ} (hst : s ≤ t) (ht : 0 < 1 - t + η) :
    heightLength (1 - s) η ≤ heightLength (1 - t) η :=
  Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)

lemma heightLength_lt {s t η : ℝ} (hst : s < t) (ht : 0 < 1 - t + η) :
    heightLength (1 - s) η < heightLength (1 - t) η :=
  Real.rpow_lt_rpow_of_neg ht (by linarith) (by norm_num)

end QD.Lib.DoublingScales
