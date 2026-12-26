module

public import QD.Statements.Exist.ExistNNRange

/-!
# Proof of the claim `ExistNNRange`

§1.2. The coordinate distances sum to one, so each is at most one and one of them is one.
-/

public section

namespace QD.ExistNNRange

theorem proof : QD.ExistNNRange.Stmt := by
  intro x y h
  unfold QD.IsNNBond at h
  unfold QD.supDist
  rw [Fin.sum_univ_three] at h
  refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · have key : ∀ i : Fin 3, (x i - y i).natAbs = 1 → 1 ≤ Finset.univ.sup fun i => (x i - y i).natAbs :=
      fun i hi => hi ▸ Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have : (x 0 - y 0).natAbs = 1 ∨ (x 1 - y 1).natAbs = 1 ∨ (x 2 - y 2).natAbs = 1 := by omega
    rcases this with h0 | h1 | h2
    exacts [key 0 h0, key 1 h1, key 2 h2]

end QD.ExistNNRange
