module

public import QD.Lib.WalkOps

/-!
# Library: the entries of the walk on `ℤ³` are nonnegative

Under (C3) the walk `S` of §1.2 has nonnegative entries.
-/

@[expose] public section

open QD.Lib.WalkOps

namespace QD.Lib.WalkNonneg

variable {c : Cond}

/-- Under (C3) the entries of `S` are nonnegative. -/
lemma walk_nonneg (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x z : Site) : 0 ≤ walk c x z := by
  rw [walk_eq]
  refine add_nonneg ?_ (Finset.sum_nonneg fun j _ => add_nonneg ?_ ?_)
  · split_ifs
    · linarith [hdeg x]
    · exact le_rfl
  · split_ifs
    · exact hc _ _
    · exact le_rfl
  · split_ifs
    · exact hc _ _
    · exact le_rfl

end QD.Lib.WalkNonneg
