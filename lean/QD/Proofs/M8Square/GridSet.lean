module

public import QD.Proofs.M8Square.Hyp

/-!
# Lemma 13.10, item (1''): the concrete grid `gridSet d`

Deterministic. With `1 ≤ ℓ_in ≤ ℓ`: every point of `gridSet d` lies in `[s₀, s_fin]`, both ends are points (so the grid runs
from `s₀` to `s_fin`: `grid_gridSet_zero`, `grid_gridSet_K`), and every correction time in `[s₀, s_fin]` is a point
(`corr_mem_gridSet`).
-/

@[expose] public section

open Finset

namespace QD.M8Square

lemma corrSet_mem {ℓ ℓin t : ℝ} (hL1 : 1 ≤ ℓin) (ht : t ∈ corrSet ℓ ℓin) :
    M8.startTime ℓin ≤ t ∧ t ≤ M8.finTime ℓ := by
  classical
  unfold corrSet at ht
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  obtain ⟨-, hi1, hiℓ⟩ := by simpa only [mem_filter, mem_range] using hi
  have hL0 : 0 < ℓin := by linarith
  have h2 : ℓin ≤ 2 ^ i * ℓin := le_mul_of_one_le_left hL0.le (one_le_pow₀ (by norm_num))
  unfold M8.startTime M8.finTime
  constructor
  · linarith [Real.rpow_le_rpow_of_nonpos hL0 h2 (by norm_num : (-2 : ℝ) ≤ 0)]
  · linarith [Real.rpow_le_rpow_of_nonpos (by positivity) hiℓ.le (by norm_num : (-2 : ℝ) ≤ 0)]

/-- Every point of the grid lies in `[s₀, s_fin]`. -/
lemma mem_gridSet_Icc {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) {t : ℝ} (ht : t ∈ gridSet d) :
    d.s₀ ≤ t ∧ t ≤ d.sFin := by
  classical
  unfold gridSet at ht
  rcases mem_union.1 ht with h | h
  · rcases mem_union.1 h with h | h
    · rcases mem_insert.1 h with rfl | h
      · exact ⟨le_rfl, hs⟩
      · rw [mem_singleton.1 h]
        exact ⟨hs, le_rfl⟩
    · exact corrSet_mem hL1 h
  · have := (mem_filter.1 h).2
    exact ⟨this.1.le, this.2.le⟩

lemma s₀_mem_gridSet (d : Det) : d.s₀ ∈ gridSet d := by
  classical
  unfold gridSet
  exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))

lemma sFin_mem_gridSet (d : Det) : d.sFin ∈ gridSet d := by
  classical
  unfold gridSet
  exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))

lemma gridSet_nonempty (d : Det) : (gridSet d).Nonempty := ⟨_, s₀_mem_gridSet d⟩

/-- Every correction time in `[s₀, s_fin]` is a point of the grid. -/
lemma corr_mem_gridSet {d : Det} (hL1 : 1 ≤ d.ℓin) {t : ℝ} (ht : M8.IsCorrectionTime d.ℓ d.ℓin t) :
    t ∈ gridSet d := by
  classical
  rcases ht with rfl | ⟨i, hi1, hiℓ, rfl⟩ | rfl
  · exact s₀_mem_gridSet d
  · unfold gridSet corrSet
    refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, ?_, rfl⟩))
    have hi : (i : ℝ) < ⌈d.ℓ⌉₊ := by
      have h1 : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ i ≤ 2 ^ i * d.ℓin := le_mul_of_one_le_right (by positivity) hL1
      linarith [Nat.le_ceil d.ℓ]
    simp only [mem_filter, mem_range]
    exact ⟨by exact_mod_cast hi, hi1, hiℓ⟩
  · exact sFin_mem_gridSet d

lemma gridSet_min {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) : (gridSet d).min' (gridSet_nonempty d) = d.s₀ :=
  le_antisymm (min'_le _ _ (s₀_mem_gridSet d)) (le_min' _ _ _ fun _ h => (mem_gridSet_Icc hL1 hs h).1)

lemma gridSet_max {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) : (gridSet d).max' (gridSet_nonempty d) = d.sFin :=
  le_antisymm (max'_le _ _ _ fun _ h => (mem_gridSet_Icc hL1 hs h).2) (le_max' _ _ (sFin_mem_gridSet d))

/-- The grid starts at `s₀`. -/
lemma grid_gridSet_zero {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) : grid (gridSet d) 0 = d.s₀ := by
  rw [grid_zero (gridSet_nonempty d), gridSet_min hL1 hs]

/-- The grid ends at `s_fin` after `gridK d` stretches (and stays there). -/
lemma grid_gridSet_K {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) {i : ℕ} (hi : gridK d ≤ i) :
    grid (gridSet d) i = d.sFin := by
  rw [grid_eq_max (gridSet_nonempty d) hi, gridSet_max hL1 hs]

/-- Every grid point lies in `[s₀, s_fin]`. -/
lemma grid_gridSet_Icc {d : Det} (hL1 : 1 ≤ d.ℓin) (hs : d.s₀ ≤ d.sFin) (i : ℕ) :
    d.s₀ ≤ grid (gridSet d) i ∧ grid (gridSet d) i ≤ d.sFin := by
  have h := grid_mem_Icc (gridSet_nonempty d) i
  rw [gridSet_min hL1 hs, gridSet_max hL1 hs] at h
  exact h

/-- At most `log₂⌈ℓ⌉ + 1` correction times between `s₀` and `s_fin`. -/
lemma card_corrSet_le {ℓ ℓin : ℝ} (hL1 : 1 ≤ ℓin) : (corrSet ℓ ℓin).card ≤ Nat.log 2 ⌈ℓ⌉₊ + 1 := by
  classical
  unfold corrSet
  refine card_image_le.trans ((card_le_card fun i hi => ?_).trans (card_range _).le)
  obtain ⟨-, -, hiℓ⟩ := by simpa only [mem_filter, mem_range] using hi
  have h1 : (2 : ℝ) ^ i ≤ 2 ^ i * ℓin := le_mul_of_one_le_right (by positivity) hL1
  have h2 : ((2 ^ i : ℕ) : ℝ) ≤ (⌈ℓ⌉₊ : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ℓ]
  have h3 : 2 ^ i ≤ ⌈ℓ⌉₊ := by exact_mod_cast h2
  exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h3))

/-- **The number of stretches**: `gridK d ≤ log₂⌈ℓ⌉ + j_fin + 3`. -/
lemma gridK_le {d : Det} (hL1 : 1 ≤ d.ℓin) : gridK d ≤ Nat.log 2 ⌈d.ℓ⌉₊ + d.jfin + 3 := by
  classical
  have h1 : (gridSet d).card ≤ 2 + (Nat.log 2 ⌈d.ℓ⌉₊ + 1) + (d.jfin + 1) := by
    unfold gridSet
    refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ (card_corrSet_le hL1)))
      ((card_filter_le _ _).trans (card_image_le.trans (card_range _).le)))
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  unfold gridK
  omega

end QD.M8Square
