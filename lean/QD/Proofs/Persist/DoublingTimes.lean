module

public import QD.Lib.DoublingScales
public import QD.Proofs.Persist.Height

/-!
# Persistence: the times of the doubling intervals

Proposition 8.11, Definition 8.4 (the doubling intervals, `QD.M4.doublingIndex`) and the proof of Proposition 8.11 (Step 5).
With
`h(t) = (1 - t + η)^{-1/2}`, `h_in = h(s_in) < h_fin = h(s_fin)`, the `m`-th doubling interval starts at the time
`d_m = 1 + η - (h_in 2^m)^{-2}` at which `h = h_in 2^m`, and ends at `e_m = d_{m+1}` for `m < m_last`, at `s_fin` for
`m = m_last = ⌈log₂(h_fin/h_in)⌉ - 1`. A time `t ∈ [s_in, s_fin]` lies in the interval of index `doublingIndex h_in h_fin h(t)`,
and `∫_{d_m}^{d_{m+1}} h² = 2 log 2` over a complete interval. These are the hypotheses on the times of
`QD.Persist.schatten_steps`.
-/

public section

namespace QD.Persist

open QD.Lib.DoublingScales

/-- The start `d_m = 1 + η - (h_in 2^m)^{-2}` of the `m`-th doubling interval. -/
noncomputable def dTime (η hIn : ℝ) (m : ℕ) : ℝ :=
  1 + η - ((hIn * 2 ^ m) ^ 2)⁻¹

variable {η sIn sFin : ℝ}

lemma heightLength_dTime {hIn : ℝ} (h0 : 0 < hIn) (m : ℕ) : heightLength (1 - dTime η hIn m) η = hIn * 2 ^ m := by
  have hp : 0 < hIn * 2 ^ m := by positivity
  unfold heightLength dTime
  rw [show 1 - (1 + η - ((hIn * 2 ^ m) ^ 2)⁻¹) + η = ((hIn * 2 ^ m) ^ 2)⁻¹ by ring, ← Real.rpow_natCast,
    ← Real.rpow_neg_one, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  norm_num

lemma one_sub_dTime_pos {hIn : ℝ} (h0 : 0 < hIn) (m : ℕ) : 0 < 1 - dTime η hIn m + η := by
  unfold dTime
  have : 0 < ((hIn * 2 ^ m) ^ 2)⁻¹ := by positivity
  linarith

/-- On `t < 1 + η`, the time is determined by `h(t)`: `t ≤ t'` iff `h(t) ≤ h(t')`. -/
lemma le_of_heightLength_le {t t' : ℝ} (ht : 0 < 1 - t' + η) (h : heightLength (1 - t') η ≤ heightLength (1 - t) η) :
    t' ≤ t := by
  by_contra hlt
  exact (heightLength_lt (not_le.1 hlt) ht).not_ge h |>.elim

section

variable (hsIF : sIn < sFin) (hpos : 0 < 1 - sFin + η)
include hsIF hpos

lemma hIn_pos : 0 < heightLength (1 - sIn) η := by
  unfold heightLength
  exact Real.rpow_pos_of_pos (by linarith) _

lemma hIn_lt_hFin : heightLength (1 - sIn) η < heightLength (1 - sFin) η := heightLength_lt hsIF hpos

lemma dTime_zero : dTime η (heightLength (1 - sIn) η) 0 = sIn := by
  have h1 : 0 < 1 - sIn + η := by linarith
  unfold dTime
  rw [pow_zero, mul_one, QD.Lib.PersistShared.heightLength_sq h1, inv_inv]
  ring

lemma dTime_mono {m m' : ℕ} (h : m ≤ m') :
    dTime η (heightLength (1 - sIn) η) m ≤ dTime η (heightLength (1 - sIn) η) m' := by
  have h0 := hIn_pos hsIF hpos
  refine le_of_heightLength_le (one_sub_dTime_pos h0 m) ?_
  rw [heightLength_dTime h0, heightLength_dTime h0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) h0.le

lemma sIn_le_dTime (m : ℕ) : sIn ≤ dTime η (heightLength (1 - sIn) η) m :=
  (dTime_zero hsIF hpos).symm.le.trans (dTime_mono hsIF hpos (Nat.zero_le m))

/-- **`∫ h² = 2 log 2` over a complete doubling interval.** -/
lemma integral_dTime (m : ℕ) :
    ∫ u in dTime η (heightLength (1 - sIn) η) m..dTime η (heightLength (1 - sIn) η) (m + 1),
      heightLength (1 - u) η ^ 2 = 2 * Real.log 2 := by
  have h0 := hIn_pos hsIF hpos
  rw [integral_heightLength_sq (dTime_mono hsIF hpos (Nat.le_succ m)) (one_sub_dTime_pos h0 _), heightLength_dTime h0,
    heightLength_dTime h0, pow_succ, ← mul_assoc, Real.log_mul (by positivity) two_ne_zero]
  ring

end

end QD.Persist
