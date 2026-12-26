module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Persistence: the pieces between the inserted corrections

Proposition 8.11 (Step 2: "Between the inserted corrections … adding the jumps at the
corrections"). The times `s_in`, the corrections `T ⊆ (s_in, s_fin]` and `s_fin`, sorted, cut `[s_in, s_fin]` into
`pieceCount` pieces `[t_j, t_{j+1}]` with no correction strictly inside; every time of `[s_in, s_fin]` lies in one of them.
-/

public section

namespace QD.Persist

open Finset

/-- The endpoints of the pieces: `s_in`, `s_fin` and the corrections. -/
@[expose] noncomputable def pieceSet (sIn sFin : NNReal) (T : Finset NNReal) : Finset NNReal :=
  insert sIn (insert sFin T)

/-- The `j`-th endpoint, in increasing order (`s_fin` beyond the last). -/
@[expose] noncomputable def pieceTime (sIn sFin : NNReal) (T : Finset NNReal) (j : ℕ) : NNReal :=
  if h : j < (pieceSet sIn sFin T).card then (pieceSet sIn sFin T).orderEmbOfFin rfl ⟨j, h⟩ else sFin

/-- The number of pieces. -/
@[expose] noncomputable def pieceCount (sIn sFin : NNReal) (T : Finset NNReal) : ℕ :=
  (pieceSet sIn sFin T).card - 1

variable {sIn sFin : NNReal} {T : Finset NNReal}

lemma mem_pieceSet (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) {u : NNReal}
    (hu : u ∈ pieceSet sIn sFin T) : sIn ≤ u ∧ u ≤ sFin := by
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨le_rfl, hsIF.le⟩
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨hsIF.le, le_rfl⟩
  exact ⟨(hT u hu).1.le, (hT u hu).2⟩

lemma one_lt_card_pieceSet (hsIF : sIn < sFin) : 1 < (pieceSet sIn sFin T).card :=
  one_lt_card.2 ⟨sIn, mem_insert_self _ _, sFin, mem_insert_of_mem (mem_insert_self _ _), hsIF.ne⟩

lemma pieceCount_pos (hsIF : sIn < sFin) : 0 < pieceCount sIn sFin T := by
  have := one_lt_card_pieceSet (T := T) hsIF
  unfold pieceCount
  omega

lemma pieceCount_le : pieceCount sIn sFin T ≤ T.card + 1 := by
  unfold pieceCount pieceSet
  have h1 := card_insert_le sIn (insert sFin T)
  have h2 := card_insert_le sFin T
  omega

lemma pieceTime_zero (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) : pieceTime sIn sFin T 0 = sIn := by
  have hc := one_lt_card_pieceSet (T := T) hsIF
  have h0 : 0 < (pieceSet sIn sFin T).card := by omega
  simp only [pieceTime, h0, ↓reduceDIte]
  rw [orderEmbOfFin_zero rfl h0]
  exact le_antisymm (min'_le _ _ (mem_insert_self _ _)) (le_min' _ _ _ fun u hu => (mem_pieceSet hsIF hT hu).1)

lemma pieceTime_count (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) :
    pieceTime sIn sFin T (pieceCount sIn sFin T) = sFin := by
  have hc := one_lt_card_pieceSet (T := T) hsIF
  have h0 : 0 < (pieceSet sIn sFin T).card := by omega
  have hlt : pieceCount sIn sFin T < (pieceSet sIn sFin T).card := by unfold pieceCount; omega
  simp only [pieceTime, hlt, ↓reduceDIte]
  have e := orderEmbOfFin_last (s := pieceSet sIn sFin T) rfl h0
  simp only [pieceCount] at e ⊢
  rw [e]
  exact le_antisymm (max'_le _ _ _ fun u hu => (mem_pieceSet hsIF hT hu).2)
    (le_max' _ _ (mem_insert_of_mem (mem_insert_self _ _)))

lemma pieceTime_le (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) (j : ℕ) :
    sIn ≤ pieceTime sIn sFin T j ∧ pieceTime sIn sFin T j ≤ sFin := by
  by_cases hlt : j < (pieceSet sIn sFin T).card
  · have h := mem_pieceSet hsIF hT (orderEmbOfFin_mem (pieceSet sIn sFin T) rfl ⟨j, hlt⟩)
    simp only [pieceTime, hlt, ↓reduceDIte]
    exact h
  · simp only [pieceTime, hlt, ↓reduceDIte]
    exact ⟨hsIF.le, le_rfl⟩

/-- The endpoints increase strictly up to the last one. -/
lemma pieceTime_strictMono {i j : ℕ} (hij : i < j) (hj : j ≤ pieceCount sIn sFin T) (hsIF : sIn < sFin) :
    pieceTime sIn sFin T i < pieceTime sIn sFin T j := by
  have hc := one_lt_card_pieceSet (T := T) hsIF
  have hjl : j < (pieceSet sIn sFin T).card := by unfold pieceCount at hj; omega
  have hil : i < (pieceSet sIn sFin T).card := by omega
  simp only [pieceTime, hjl, hil, ↓reduceDIte]
  exact (pieceSet sIn sFin T).orderEmbOfFin rfl |>.strictMono (Fin.mk_lt_mk.2 hij)

lemma pieceTime_monotone (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) :
    Monotone (pieceTime sIn sFin T) := by
  intro i j hij
  rcases hij.lt_or_eq with hij | rfl
  · by_cases hj : j ≤ pieceCount sIn sFin T
    · exact (pieceTime_strictMono hij hj hsIF).le
    · have hjl : ¬ j < (pieceSet sIn sFin T).card := by unfold pieceCount at hj; omega
      simp only [pieceTime, hjl, ↓reduceDIte]
      exact (pieceTime_le hsIF hT i).2
  · exact le_rfl

/-- **No correction lies strictly inside a piece.** -/
lemma not_mem_between {j : ℕ} (hj : j < pieceCount sIn sFin T) (hsIF : sIn < sFin) :
    ∀ u ∈ T, ¬ (pieceTime sIn sFin T j < u ∧ u < pieceTime sIn sFin T (j + 1)) := by
  rintro u hu ⟨h1, h2⟩
  have hc := one_lt_card_pieceSet (T := T) hsIF
  have hmem : u ∈ pieceSet sIn sFin T := mem_insert_of_mem (mem_insert_of_mem hu)
  rw [← Finset.mem_coe, ← range_orderEmbOfFin (pieceSet sIn sFin T) rfl] at hmem
  obtain ⟨⟨i, hi⟩, rfl⟩ := hmem
  have hjl : j + 1 < (pieceSet sIn sFin T).card := by unfold pieceCount at hj; omega
  have hjl' : j < (pieceSet sIn sFin T).card := by omega
  simp only [pieceTime, hjl, hjl', ↓reduceDIte] at h1 h2
  have e1 := ((pieceSet sIn sFin T).orderEmbOfFin rfl).lt_iff_lt.1 h1
  have e2 := ((pieceSet sIn sFin T).orderEmbOfFin rfl).lt_iff_lt.1 h2
  simp only [Fin.mk_lt_mk] at e1 e2
  omega

/-- **Every time of `[s_in, s_fin]` lies in a piece.** -/
lemma exists_piece (hsIF : sIn < sFin) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) {s : NNReal} (h1 : sIn ≤ s)
    (h2 : s ≤ sFin) : ∃ j < pieceCount sIn sFin T, pieceTime sIn sFin T j ≤ s ∧ s ≤ pieceTime sIn sFin T (j + 1) := by
  classical
  have hK := pieceCount_pos (T := T) hsIF
  have hex : ∃ j, s ≤ pieceTime sIn sFin T (j + 1) :=
    ⟨pieceCount sIn sFin T - 1, by rw [Nat.sub_add_cancel hK, pieceTime_count hsIF hT]; exact h2⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (show s ≤ pieceTime sIn sFin T (pieceCount sIn sFin T - 1 + 1) by
      rw [Nat.sub_add_cancel hK, pieceTime_count hsIF hT]; exact h2)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pieceTime_zero hsIF hT]; exact h1
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h0] at hmin
      exact (not_le.1 hmin).le

end QD.Persist
