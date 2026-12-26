module

public import QD.Defs.M1.Lattice

/-!
# Library: nearest-neighbour bonds are symmetric

(Promoted from the proofs of Lemma 14.16 and Lemma 14.8.)
-/

@[expose] public section

namespace QD.Lib.NNBond

/-- Nearest-neighbour bonds are symmetric. -/
lemma isNNBond_swap {x y : Fin 3 → ℤ} (h : IsNNBond x y) : IsNNBond y x := by
  unfold IsNNBond at h ⊢
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by omega

end QD.Lib.NNBond
