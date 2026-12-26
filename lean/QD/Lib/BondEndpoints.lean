module

public import QD.Defs.M2.Directions
public import QD.Defs.M5.Graphs

/-!
# Library: the two endpoints of an oriented bond are neighbours

The endpoints of an oriented bond `{x, x + eᵢ}` of `Λ` (`QD.BondIndex`) are adjacent in the nearest-neighbour graph of `Λ`
(`QD.nnGraph`); in particular they are different sites (`SimpleGraph.Adj.ne`).
-/

@[expose] public section

namespace QD.Lib.BondEndpoints

variable {Λ : Finset (Fin 3 → ℤ)}

lemma adj_upper (b : BondIndex Λ) : (nnGraph Λ).Adj b.1.1 b.upper := by
  rw [nnGraph, SimpleGraph.fromRel_adj]
  have h : ∀ i, (b.1.1.1 i - b.upper.1 i).natAbs = if i = b.1.2 then 1 else 0 := fun i => by
    simp only [BondIndex.upper, coordVec, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  refine ⟨fun e => ?_, Or.inl ?_⟩
  · have h1 := h b.1.2
    rw [ite_eq_left rfl, ← e] at h1
    omega
  · unfold IsNNBond
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end QD.Lib.BondEndpoints
