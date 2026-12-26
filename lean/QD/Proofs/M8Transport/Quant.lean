module

public import QD.Defs.M8.Count

/-!
# Lemma 13.13: the order statistics behind the cell quantiles `u(Q)`

§13.8: at least `r` of the values are at least the `r`-th largest, and all but `r - 1` are at most it.
-/

public section

namespace QD.M8Transport

/-- The `r`-th largest value is attained, at least `r` values are at least it, at least `|T| - r + 1` values are at most it, and it
is at least every `t` which `r` values reach. -/
lemma kthLargest_spec {α : Type*} (T : Finset α) (f : α → ℝ) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ T.card) :
    (∃ x ∈ T, f x = M8.kthLargest T f r) ∧ r ≤ (T.filter fun x => M8.kthLargest T f r ≤ f x).card ∧
      T.card - r + 1 ≤ (T.filter fun x => f x ≤ M8.kthLargest T f r).card ∧
      ∀ t : ℝ, r ≤ (T.filter fun x => t ≤ f x).card → t ≤ M8.kthLargest T f r := by
  classical
  set l := (T.val.map f).sort (· ≥ ·) with hl
  have hlen : l.length = T.card := by rw [hl, Multiset.length_sort, Multiset.card_map, Finset.card_val]
  have hr' : r - 1 < l.length := by omega
  set v := l[r - 1] with hv
  have hkth : M8.kthLargest T f r = v := by
    unfold M8.kthLargest
    rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hmono : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[j] ≤ l[i] := by
    intro i j hi hj hij
    rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_getElem.1 hpw i j hi hj h
    · subst h
      exact le_rfl
  have hcount : ∀ (q : ℝ → Prop) [DecidablePred q], (T.filter fun x => q (f x)).card = l.countP fun y => q y := by
    intro q _
    rw [← Multiset.coe_countP, hl, Multiset.sort_eq, Multiset.countP_map]
    rfl
  have hsplit : ∀ (q : ℝ → Bool) (n : ℕ), l.countP q = (l.take n).countP q + (l.drop n).countP q := by
    intro q n
    rw [← List.countP_append, List.take_append_drop]
  have htake : ∀ y ∈ l.take r, v ≤ y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hy
    exact hmono i (r - 1) (by omega) hr' (by omega)
  have hdrop : ∀ y ∈ l.drop (r - 1), y ≤ v := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hy
    exact hmono (r - 1) _ hr' (by omega) (by omega)
  rw [hkth]
  refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
  · have h : v ∈ T.val.map f := by
      rw [← Multiset.mem_sort (r := (· ≥ ·)), ← hl]
      exact List.getElem_mem hr'
    exact Multiset.mem_map.1 h
  · rw [hcount (fun y => v ≤ y), hsplit _ r]
    refine le_trans (le_of_eq ?_) (Nat.le_add_right _ _)
    rw [List.countP_eq_length.2 fun y hy => decide_eq_true (htake y hy), List.length_take]
    omega
  · rw [hcount (fun y => y ≤ v), hsplit _ (r - 1)]
    refine le_trans (le_of_eq ?_) (Nat.le_add_left _ _)
    rw [List.countP_eq_length.2 fun y hy => decide_eq_true (hdrop y hy), List.length_drop]
    omega
  · by_contra h
    push Not at h
    rw [hcount (fun y => t ≤ y), hsplit _ (r - 1),
      show (l.drop (r - 1)).countP (fun y => decide (t ≤ y)) = 0 from List.countP_eq_zero.2 fun y hy => by
        simpa using (hdrop y hy).trans_lt h, add_zero] at ht
    have h2 := ht.trans List.countP_le_length
    rw [List.length_take] at h2
    omega

end QD.M8Transport
