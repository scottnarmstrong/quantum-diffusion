module

public import QD.Defs.M8.Weight

/-!
# Library: membership in the set of orders `|k| ≤ q` (§13.3)
-/

public section

namespace QD.Lib.OrdersUpTo

/-- The orders retained up to `q` are the multi-indices with `|k| ≤ q`. -/
lemma mem_ordersUpTo {q : ℕ} {k : Fin 3 → ℕ} : k ∈ M8.ordersUpTo q ↔ multiIndexAbs k ≤ q := by
  rw [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

end QD.Lib.OrdersUpTo
