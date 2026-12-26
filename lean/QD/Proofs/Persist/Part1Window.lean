module

public import QD.Proofs.Persist.Shared01Facts

/-!
# Persistence, the column part: the window of a multi-index and the tested multi-indices

Proposition 8.11 ("the integrands ... are set to zero ... from the first correction after which `k` is
not tested"). With jumps, `q_max(t) = q_max(s_in) - 3 #{u ∈ T : u ≤ t}` decreases; the window of an order `q` ends at the first
correction `u ∈ T` with `q_max(u) < q` (at `s_fin` if there is none): `colWindow`. Before the window `q ≤ q_max` (`le_qmax_of_lt`),
and a time at which `q ≤ q_max` lies in the window (`le_colWindow`). For the continuation `T = ∅` and the window is `[s_in, s_fin]`.
`kBox Q`: the multi-indices with all entries `≤ Q`, `(Q+1)³` of them, containing those of order `≤ Q`.
-/

public section

open scoped NNReal

namespace QD.Persist

/-- The end of the window of the order `q`: the first correction after which `q_max < q`, else `s_fin`. -/
noncomputable def colWindow (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (q : ℕ) (sFin : ℝ≥0) : ℝ≥0 :=
  if h : (T.filter fun u => qmax u < q).Nonempty then (T.filter fun u => qmax u < q).min' h else sFin

lemma colWindow_empty (qmax : ℝ≥0 → ℕ) (q : ℕ) (sFin : ℝ≥0) : colWindow ∅ qmax q sFin = sFin := by
  unfold colWindow
  simp

variable {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn q : ℕ} {sIn sFin : ℝ≥0}

lemma qmax_anti (hqm : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) {u v : ℝ≥0} (huv : u ≤ v) :
    qmax v ≤ qmax u := by
  rw [hqm u, hqm v]
  have : (T.filter fun w => w ≤ u).card ≤ (T.filter fun w => w ≤ v).card :=
    Finset.card_le_card fun w hw => by
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans huv⟩
  omega

lemma qmax_le_in (hqm : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) (u : ℝ≥0) : qmax u ≤ qmaxIn := by
  rw [hqm u]; omega

lemma qmax_sIn (hqm : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) :
    qmax sIn = qmaxIn := by
  rw [hqm sIn]
  have : (T.filter fun v => v ≤ sIn) = ∅ := Finset.filter_eq_empty_iff.2 fun u hu => not_le.2 (hT u hu).1
  rw [this, Finset.card_empty]
  omega

lemma colWindow_bounds (hT : ∀ u ∈ T, sIn < u ∧ u ≤ sFin) (hsIF : sIn < sFin) :
    sIn < colWindow T qmax q sFin ∧ colWindow T qmax q sFin ≤ sFin := by
  unfold colWindow
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    exact hT _ (Finset.mem_filter.1 hm).1
  · exact ⟨hsIF, le_rfl⟩

/-- A time at which `q ≤ q_max` lies in the window. -/
lemma le_colWindow (hqm : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) {t : ℝ≥0} (ht : t ≤ sFin)
    (hq : q ≤ qmax t) : t ≤ colWindow T qmax q sFin := by
  unfold colWindow
  split_ifs with h
  · by_contra hlt
    push Not at hlt
    have hm := Finset.mem_filter.1 (Finset.min'_mem _ h)
    have := qmax_anti hqm hlt.le
    omega
  · exact ht

/-- Before the end of the window, `q ≤ q_max`. -/
lemma le_qmax_of_lt (hqm : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) (hq : q ≤ qmaxIn) {t : ℝ≥0}
    (ht : t < colWindow T qmax q sFin) : q ≤ qmax t := by
  by_contra hlt
  push Not at hlt
  by_cases hne : (T.filter fun v => v ≤ t).Nonempty
  · set u := (T.filter fun v => v ≤ t).max' hne with hu
    have humem := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hset : (T.filter fun v => v ≤ u) = (T.filter fun v => v ≤ t) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1, h.2.trans humem.2⟩
      · exact fun h => ⟨h.1, Finset.le_max' _ v (Finset.mem_filter.2 h)⟩
    have hqu : qmax u = qmax t := by rw [hqm u, hqm t, hset]
    have hbad : u ∈ T.filter fun v => qmax v < q := Finset.mem_filter.2 ⟨humem.1, by omega⟩
    have hne' : (T.filter fun v => qmax v < q).Nonempty := ⟨u, hbad⟩
    have hle : colWindow T qmax q sFin ≤ u := by
      unfold colWindow
      simp only [hne', ↓reduceDIte]
      exact Finset.min'_le _ _ hbad
    exact absurd (ht.trans_le (hle.trans humem.2)) (lt_irrefl t)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hqm t, hne, Finset.card_empty] at hlt
    omega

/-- The multi-indices with all entries `≤ Q`. -/
noncomputable def kBox (Q : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.range (Q + 1)

lemma card_kBox (Q : ℕ) : (kBox Q).card = (Q + 1) ^ 3 := by
  simp [kBox, Fintype.card_piFinset]

lemma mem_kBox {Q : ℕ} {k : Fin 3 → ℕ} (hk : multiIndexAbs k ≤ Q) : k ∈ kBox Q := by
  rw [kBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine le_trans ?_ hk
  unfold multiIndexAbs
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)

end QD.Persist
