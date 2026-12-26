module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Set.Basic

/-!
# Library: a compact subset of an open interval lies in a closed subinterval

"Let `I ⊂ (-2,2)` be a compact interval containing `supp F`" (e.g. proof of Proposition 3.7): a compact `K ⊆ (u, v)` lies in
some `[a, b]` with `u < a ≤ b < v`.
-/

@[expose] public section

namespace QD.Lib.CompactInterval

/-- A compact subset of `(u, v)` lies in a closed interval `[a, b]` with `u < a ≤ b < v` (`u < v`). -/
lemma exists_Icc_of_subset_Ioo {K : Set ℝ} (hK : IsCompact K) {u v : ℝ} (huv : u < v) (h : K ⊆ Set.Ioo u v) :
    ∃ a b : ℝ, u < a ∧ a ≤ b ∧ b < v ∧ K ⊆ Set.Icc a b := by
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · refine ⟨(u + v) / 2, (u + v) / 2, by linarith only [huv], le_rfl, by linarith only [huv], ?_⟩
    rw [hK0]
    exact Set.empty_subset _
  · have hi := h (hK.sInf_mem hne)
    have hs := h (hK.sSup_mem hne)
    exact ⟨sInf K, sSup K, hi.1, csInf_le_csSup hne hK.bddBelow hK.bddAbove, hs.2,
      fun x hx => ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩⟩

end QD.Lib.CompactInterval
