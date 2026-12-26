module

public import QD.Defs.M4.Tests
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Proposition 11.5: the boxes of the tests on one doubling interval

Source: ("for every doubling interval `[s_a, s_b]`") and the boxes `𝒦(h₀)` of the tests
(Definition 8.4). With `h_a = 2^k h_J` and `h_a < h_b ≤ 2 h_a`, the doubling interval of the setting `[s_J, s_b]` has the index
`k`
at every time of `[s_a, s_b]`, the right end included (`doublingStart_closed`); on `[s_a, s_b)` this is also the index of the
setting `[s_J, s_fin]` (`doublingStart_of_lt`). So the tests read with the final time `s_b` use the boxes of the interval on all
of `[s_a, s_b]`: they are closed in the time up to the right end, and agree with the tests of the statement before it.
-/

@[expose] public section

namespace QD.FContinuation

variable {hJ ha hb h : ℝ} {k : ℕ}

private lemma k_le_logb (hJ0 : 0 < hJ) (hak : ha = 2 ^ k * hJ) (hah : ha ≤ h) : (k : ℝ) ≤ Real.logb 2 (h / hJ) := by
  have ha0 : 0 < ha := by rw [hak]; positivity
  rw [Real.le_logb_iff_rpow_le one_lt_two (div_pos (ha0.trans_le hah) hJ0), Real.rpow_natCast, le_div_iff₀ hJ0, ← hak]
  exact hah

private lemma logb_lt_succ (hJ0 : 0 < hJ) (hak : ha = 2 ^ k * hJ) (h0 : 0 < h) (hlt : h < 2 * ha) :
    Real.logb 2 (h / hJ) < (k : ℝ) + 1 := by
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (div_pos h0 hJ0), div_lt_iff₀ hJ0]
  have e : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 * 2 ^ k := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]; ring
  rw [e]
  linarith

private lemma lt_logb (hJ0 : 0 < hJ) (hak : ha = 2 ^ k * hJ) (hab : ha < hb) : (k : ℝ) < Real.logb 2 (hb / hJ) := by
  have ha0 : 0 < ha := by rw [hak]; positivity
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (div_pos (ha0.trans hab) hJ0), Real.rpow_natCast, lt_div_iff₀ hJ0, ← hak]
  exact hab

/-- From `s_a` on (heights `h ≥ h_a`; the index is capped at the last interval) the doubling interval of `[s_J, s_b]` starts at `h_a`. -/
lemma doublingStart_closed (hJ0 : 0 < hJ) (hak : ha = 2 ^ k * hJ) (hab : ha < hb) (hb2 : hb ≤ 2 * ha) (hah : ha ≤ h) :
    M4.doublingStart hJ hb h = ha := by
  have ha0 : 0 < ha := by rw [hak]; positivity
  have hceil : ⌈Real.logb 2 (hb / hJ)⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    refine ⟨by simpa using lt_logb hJ0 hak hab, ?_⟩
    rw [Real.logb_le_iff_le_rpow one_lt_two (div_pos (ha0.trans hab) hJ0), div_le_iff₀ hJ0, Real.rpow_natCast,
      pow_succ]
    rw [hak] at hb2
    linarith
  have hfloor : k ≤ ⌊Real.logb 2 (h / hJ)⌋₊ := Nat.le_floor (k_le_logb hJ0 hak hah)
  unfold M4.doublingStart M4.doublingIndex
  rw [hceil, Nat.add_sub_cancel, min_eq_right hfloor, hak]
  ring

/-- On `[s_a, s_b)` (heights `h_a ≤ h < h_b ≤ h_fin`) the doubling interval of `[s_J, s_fin]` starts at `h_a`. -/
lemma doublingStart_of_lt {hF : ℝ} (hJ0 : 0 < hJ) (hak : ha = 2 ^ k * hJ) (hab : ha < hb) (hb2 : hb ≤ 2 * ha)
    (hbF : hb ≤ hF) (hah : ha ≤ h) (hhb : h < hb) : M4.doublingStart hJ hF h = ha := by
  have ha0 : 0 < ha := by rw [hak]; positivity
  have hceil : k + 1 ≤ ⌈Real.logb 2 (hF / hJ)⌉₊ := by
    refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
    exact (lt_logb hJ0 hak hab).trans_le (Real.logb_le_logb_of_le one_lt_two (div_pos (ha0.trans hab) hJ0)
      (div_le_div_of_nonneg_right hbF hJ0.le))
  have hfloor : ⌊Real.logb 2 (h / hJ)⌋₊ = k := by
    refine le_antisymm ?_ (Nat.le_floor (k_le_logb hJ0 hak hah))
    refine Nat.le_of_lt_succ ((Nat.floor_lt ((Nat.cast_nonneg k).trans (k_le_logb hJ0 hak hah))).2 ?_)
    push_cast
    exact logb_lt_succ hJ0 hak (ha0.trans_le hah) (hhb.trans_le hb2)
  unfold M4.doublingStart M4.doublingIndex
  rw [hfloor, min_eq_left (Nat.le_sub_one_of_lt hceil), hak]
  ring

end QD.FContinuation
