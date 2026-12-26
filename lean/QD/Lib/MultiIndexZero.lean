module

public import QD.Defs.M2.Displacement

/-!
# Library: a multi-index of order zero is zero
-/

@[expose] public section

namespace QD.Lib.MultiIndexZero

lemma multiIndexAbs_eq_zero {k : Fin 3 → ℕ} (hk : multiIndexAbs k ≤ 0) : k = 0 := by
  funext i
  have h := Nat.le_zero.1 hk
  unfold multiIndexAbs at h
  exact (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)

end QD.Lib.MultiIndexZero
