module

public import QD.Proofs.Persist.DoublingTimes

/-!
# Persistence, part 3 (Schatten): the doubling intervals and the boxes

Proposition 8.11, Definition 8.4 and the proof of Proposition 8.11 (Step 5). `mLast`, `eEnd`: the last index and the ends `e_m` of the doubling intervals (as in `DoublingTimes`,
with their
values visible here); `mem_doubling'`: the interval of a time; `doublingIndex_eq`: on `[d_m, e_m)` the doubling index of
the current length is `m` (so the boxes of Lemma 8.18 at a time of the window are those of `𝒦(h_in 2^m)`);
`doublingIndex_le_cut`: while `h ≤ n` the index is at most `⌊log₂(n/h_in)⌋`; `doublingStart_self`: at `s_in` the boxes are those
of `𝒦(h_in)`; `card_boxes_le`: there are at most `|Λ|` boxes of `𝒦(h₀)` (a box is determined by its lower corner).
-/

public section

namespace QD.Persist

open QD.Lib.DoublingScales

variable {η sIn sFin : ℝ}

/-- The last doubling index `⌈log₂(h_fin/h_in)⌉ - 1` (that of `M4.doublingIndex`). -/
@[expose] noncomputable def mLast (hIn hFin : ℝ) : ℕ := ⌈Real.logb 2 (hFin / hIn)⌉₊ - 1

/-- The end of the `m`-th doubling interval: `d_{m+1}`, or `s_fin` for the last one. -/
@[expose] noncomputable def eEnd (η hIn hFin sFin : ℝ) (m : ℕ) : ℝ :=
  if m < mLast hIn hFin then dTime η hIn (m + 1) else sFin

lemma doublingIndex_def (hIn hFin h : ℝ) :
    M4.doublingIndex hIn hFin h = min ⌊Real.logb 2 (h / hIn)⌋₊ (mLast hIn hFin) := rfl

lemma eEnd_of_lt {η hIn hFin sFin : ℝ} {m : ℕ} (h : m < mLast hIn hFin) : eEnd η hIn hFin sFin m = dTime η hIn (m + 1) := by
  unfold eEnd
  simp only [h, ↓reduceIte]

/-- `m ≤ ⌊log₂(h/h_in)⌋` iff `h_in 2^m ≤ h`. -/
lemma le_floor_logb {hIn h : ℝ} (h0 : 0 < hIn) (hh : 0 < h) {m : ℕ} (hm : hIn * 2 ^ m ≤ h) :
    m ≤ ⌊Real.logb 2 (h / hIn)⌋₊ := by
  refine Nat.le_floor ?_
  rw [Real.le_logb_iff_rpow_le one_lt_two (div_pos hh h0), Real.rpow_natCast, le_div_iff₀ h0, mul_comm]
  exact hm

section

variable (hsIF : sIn < sFin) (hpos : 0 < 1 - sFin + η)
include hsIF hpos

/-- `d_m ≤ s_fin` for `m ≤ m_last`. -/
lemma dTime_le_sFin' {m : ℕ} (hm : m ≤ mLast (heightLength (1 - sIn) η) (heightLength (1 - sFin) η)) :
    dTime η (heightLength (1 - sIn) η) m ≤ sFin := by
  have h0 := hIn_pos hsIF hpos
  have h3 := hIn_lt_hFin hsIF hpos
  unfold mLast at hm
  refine le_of_heightLength_le (one_sub_dTime_pos h0 m) ?_
  rw [heightLength_dTime h0, ← le_div_iff₀' h0]
  set y := Real.logb 2 (heightLength (1 - sFin) η / heightLength (1 - sIn) η)
  have hy0 : 0 < y := Real.logb_pos one_lt_two ((one_lt_div h0).2 h3)
  have hmy : (m : ℝ) ≤ y := by
    have h1 : (m : ℝ) + 1 ≤ ⌈y⌉₊ := by
      have := Nat.one_le_ceil_iff.2 hy0
      exact_mod_cast (show m + 1 ≤ ⌈y⌉₊ by omega)
    linarith [Nat.ceil_lt_add_one hy0.le]
  calc (2 : ℝ) ^ m = 2 ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
    _ ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two hmy
    _ = _ := Real.rpow_logb two_pos (by norm_num) (div_pos (h0.trans h3) h0)

lemma dTime_le_eEnd {m : ℕ} (hm : m ≤ mLast (heightLength (1 - sIn) η) (heightLength (1 - sFin) η)) :
    dTime η (heightLength (1 - sIn) η) m ≤ eEnd η (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) sFin m := by
  unfold eEnd
  split_ifs with h
  · exact dTime_mono hsIF hpos (Nat.le_succ m)
  · exact dTime_le_sFin' hsIF hpos hm

lemma eEnd_le_sFin (m : ℕ) : eEnd η (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) sFin m ≤ sFin := by
  unfold eEnd
  split_ifs with h
  · exact dTime_le_sFin' hsIF hpos h
  · exact le_rfl

/-- **The doubling interval of a time** (with `e_m`). -/
lemma mem_doubling' {t : ℝ} (h1 : sIn ≤ t) (h2 : t ≤ sFin) :
    let hIn := heightLength (1 - sIn) η
    let hFin := heightLength (1 - sFin) η
    let m := M4.doublingIndex hIn hFin (heightLength (1 - t) η)
    m ≤ mLast hIn hFin ∧ dTime η hIn m ≤ t ∧ t ≤ eEnd η hIn hFin sFin m ∧
      M4.doublingStart hIn hFin (heightLength (1 - t) η) = hIn * 2 ^ m := by
  intro hIn hFin m
  have h0 := hIn_pos hsIF hpos
  have h3 := hIn_lt_hFin hsIF hpos
  have ht : 0 < 1 - t + η := by linarith
  have hb := doublingStart_bounds h0 (heightLength_le h1 ht) (heightLength_le h2 hpos) h3
  have hstart : M4.doublingStart hIn hFin (heightLength (1 - t) η) = hIn * 2 ^ m := rfl
  rw [hstart] at hb
  refine ⟨min_le_right _ _, ?_, ?_, hstart⟩
  · refine le_of_heightLength_le (one_sub_dTime_pos h0 m) ?_
    rw [heightLength_dTime h0]
    exact hb.1
  · unfold eEnd
    split_ifs with h
    · refine le_of_heightLength_le ht ?_
      rw [heightLength_dTime h0, pow_succ]
      linarith [hb.2]
    · exact h2

/-- **The doubling index on `[d_m, e_m)`.** -/
lemma doublingIndex_eq {m : ℕ} (hm : m ≤ mLast (heightLength (1 - sIn) η) (heightLength (1 - sFin) η)) {t : ℝ}
    (h1 : dTime η (heightLength (1 - sIn) η) m ≤ t)
    (h2 : t < eEnd η (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) sFin m) :
    M4.doublingIndex (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - t) η) = m := by
  set hIn := heightLength (1 - sIn) η
  have h0 : 0 < hIn := hIn_pos hsIF hpos
  have htF : t ≤ sFin := h2.le.trans (eEnd_le_sFin hsIF hpos m)
  have htpos : 0 < 1 - t + η := by linarith
  have hht : 0 < heightLength (1 - t) η := by unfold heightLength; positivity
  have hge : hIn * 2 ^ m ≤ heightLength (1 - t) η := by
    rw [← heightLength_dTime h0 m]
    exact heightLength_le h1 htpos
  have hfl := le_floor_logb h0 hht hge
  rw [doublingIndex_def]
  rcases hm.lt_or_eq with hlt | heq
  · rw [eEnd_of_lt hlt] at h2
    have hlt2 : heightLength (1 - t) η < hIn * 2 ^ (m + 1) := by
      rw [← heightLength_dTime h0 (m + 1)]
      exact heightLength_lt h2 (one_sub_dTime_pos h0 (m + 1))
    have hfl2 : ⌊Real.logb 2 (heightLength (1 - t) η / hIn)⌋₊ < m + 1 := by
      rw [Nat.floor_lt (Real.logb_nonneg one_lt_two ((one_le_div h0).2 ((le_mul_of_one_le_right h0.le
        (one_le_pow₀ one_le_two)).trans hge)))]
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (div_pos hht h0), div_lt_iff₀ h0]
      rw [Real.rpow_natCast, mul_comm]
      exact hlt2
    omega
  · rw [← heq]
    exact min_eq_right (heq ▸ hfl)

end

/-- **While `h ≤ n`** the doubling index is at most `⌊log₂(n/h_in)⌋`. -/
lemma doublingIndex_le_cut {hIn hFin h N : ℝ} (h0 : 0 < hIn) (hh : 0 < h) (hN : h ≤ N) :
    M4.doublingIndex hIn hFin h ≤ ⌊Real.logb 2 (N / hIn)⌋₊ := by
  unfold M4.doublingIndex
  refine (min_le_left _ _).trans (Nat.floor_le_floor ?_)
  exact Real.logb_le_logb_of_le one_lt_two (div_pos hh h0) (div_le_div_of_nonneg_right hN h0.le)

/-- At `s_in` the doubling interval is the first one. -/
lemma doublingStart_self {hIn hFin : ℝ} (h0 : 0 < hIn) : M4.doublingStart hIn hFin hIn = hIn * 2 ^ 0 := by
  unfold M4.doublingStart M4.doublingIndex
  rw [div_self h0.ne', Real.logb_one, Nat.floor_zero, Nat.zero_min]

/-- **At most `|Λ|` boxes** of a given side in `Λ`. -/
lemma card_boxes_le (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (h₀ : ℝ) :
    (@Finset.filter _ (fun Λ' => M4.IsContinuationBox Λ n h₀ Λ') (Classical.decPred _) Λ.powerset).card ≤
      Λ.card := by
  classical
  set c : ℤ := ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ)
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun lo => box lo (lo + fun _ => c - 1)))
  intro Λ' hΛ'
  obtain ⟨hsub, lo, hi, hle, heq, hs⟩ := (Finset.mem_filter.1 hΛ').2
  have hhi : hi = lo + fun _ => c - 1 := by
    funext i
    have := hs i
    unfold boxSide at this
    simp only [Pi.add_apply]
    omega
  refine Finset.mem_image.2 ⟨lo, hsub ?_, by rw [heq, hhi]⟩
  rw [heq]
  exact Finset.mem_Icc.2 ⟨le_rfl, hle⟩

end QD.Persist
