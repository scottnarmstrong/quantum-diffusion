module

public import QD.Defs.M2.Displacement
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Algebra.Order.Sub.Prod

/-!
# Library: the two-part splits of a multi-index as an iterated sum (§6.3)
-/

public section

namespace QD.Lib.SplitSums

/-- The splits of `k` into two parts, as a sum over the first part. -/
lemma sum_splits_two {β : Type*} [AddCommMonoid β] (k : Fin 3 → ℕ) (f : (Fin 3 → ℕ) → (Fin 3 → ℕ) → β) :
    ∑ t ∈ (Finset.Iic k ×ˢ Finset.Iic k).filter (fun t => t.1 + t.2 = k), f t.1 t.2 =
      ∑ j ∈ Finset.Iic k, f j (k - j) := by
  symm
  refine Finset.sum_nbij' (fun j => (j, k - j)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Iic] at hj
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
    exact ⟨⟨hj, tsub_le_self⟩, add_tsub_cancel_of_le hj⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    exact ht.1.1
  · intro j _
    rfl
  · intro t ht
    simp only [Finset.mem_filter] at ht
    exact Prod.ext rfl (by rw [← ht.2, add_tsub_cancel_left])
  · intro j _
    rfl

end QD.Lib.SplitSums
