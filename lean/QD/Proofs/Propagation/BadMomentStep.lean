module

public import QD.Proofs.Propagation.BadMoment
public import QD.Proofs.Propagation.Intervals

/-!
# Proposition 11.1, Step 2: the displacement errors through the doubling intervals

proof of Proposition 11.1 ("From `Y_in ≤ 1/4` the lemma gives `𝗆ᵢ < 3/10` on the interval, and `Y_end < 1/16` since then
`h² = 4h₀²`"), in the form of `M3MomentconsClaim` (a) (§7.6): on each doubling interval reached by the path, if the
displacement error is at most `1/4` at its start, it is below `1/2` on the interval up to the stop and below `1/4` at a full
doubling. The start of the next interval is the full doubling of the previous one, so by induction on the rank the error is at
most `1/4` at the start of every interval reached, and below `1/2` up to the stop (`disp_lt_half`). This is deterministic, for
one path, one parameter and one coordinate.
-/

@[expose] public section

open scoped NNReal

namespace QD.Propagation

/-- The doubling interval of rank `k` from `doubling_interval`. -/
lemma isDoubling_of {η : ℝ} {sJ sF : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (k : ℕ) :
    IsDoubling η sJ sF k (dTime η (heightLength (1 - (sJ : ℝ)) η) k).toNNReal
      (min (dTime η (heightLength (1 - (sJ : ℝ)) η) (k + 1)).toNNReal sF) := by
  obtain ⟨-, h1, h2, -, h3, h4⟩ := doubling_interval (η := η) hF hJF k
  exact ⟨h1, h2, h3, h4⟩

/-- **Step 2: the displacement error stays below `1/2` up to the stop.** -/
theorem disp_lt_half {η : ℝ} {sJ sF T : ℝ≥0} (hF : 0 < 1 - (sF : ℝ) + η) (hJF : sJ ≤ sF) (hTF : T ≤ sF)
    {m : ℝ≥0 → ℝ} (h0 : m sJ ≤ 1 / 4)
    (hstep : ∀ k sa sb, IsDoubling η sJ sF k sa sb → sa ≤ T → m sa ≤ 1 / 4 → ∀ t, sa ≤ t → t ≤ min sb T →
      m t < 1 / 2 ∧ (heightLength (1 - t) η = 2 * heightLength (1 - sa) η → m t < 1 / 4)) :
    ∀ t, sJ ≤ t → t ≤ T → m t < 1 / 2 := by
  set hJ := heightLength (1 - (sJ : ℝ)) η with hhJ
  have hJpos : 0 < 1 - (sJ : ℝ) + η := by
    have : (sJ : ℝ) ≤ sF := hJF
    linarith only [hF, this]
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  set sa : ℕ → ℝ≥0 := fun k => (dTime η hJ k).toNNReal with hsa
  set sb : ℕ → ℝ≥0 := fun k => min (dTime η hJ (k + 1)).toNNReal sF with hsb
  have hsaR : ∀ k, (sa k : ℝ) = dTime η hJ k := fun k => (doubling_interval (η := η) hF hJF k).1
  have hd : ∀ k, IsDoubling η sJ sF k (sa k) (sb k) := isDoubling_of hF hJF
  -- the start of every interval reached has error at most `1/4`
  have hstart : ∀ k, sa k ≤ T → m (sa k) ≤ 1 / 4 := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : sa 0 = sJ := NNReal.coe_injective ((hsaR 0).trans (dTime_zero hJpos))
      rw [e]
      exact h0
    | succ k ih =>
      intro hT
      have hle : sa k ≤ sa (k + 1) := by
        rw [← NNReal.coe_le_coe, hsaR, hsaR]
        exact dTime_mono η hJ0 (Nat.le_succ k)
      have hbk : sb k = sa (k + 1) := min_eq_left (hT.trans hTF)
      have hh : heightLength (1 - (sa (k + 1) : ℝ)) η = 2 * heightLength (1 - (sa k : ℝ)) η := by
        rw [(hd (k + 1)).2.2.1, (hd k).2.2.1, pow_succ]
        ring
      exact (hstep k (sa k) (sb k) (hd k) (hle.trans hT) (ih (hle.trans hT)) (sa (k + 1)) hle
        (le_min hbk.ge hT)).2 hh |>.le
  intro t ht1 ht2
  have htF : (t : ℝ) ≤ sF := NNReal.coe_le_coe.2 (ht2.trans hTF)
  have h1 : dTime η hJ 0 ≤ t := by
    rw [dTime_zero hJpos]
    exact NNReal.coe_le_coe.2 ht1
  obtain ⟨k, hk1, hk2⟩ := exists_dTime_le η h1 (by linarith only [hF, htF])
  have hat : sa k ≤ t := by
    rw [← NNReal.coe_le_coe, hsaR]
    exact hk1
  have htb : t ≤ sb k := by
    refine le_min ?_ (ht2.trans hTF)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hk2.le)]
    exact hk2.le
  exact (hstep k (sa k) (sb k) (hd k) (hat.trans ht2) (hstart k (hat.trans ht2)) t hat (le_min htb ht2)).1

end QD.Propagation
