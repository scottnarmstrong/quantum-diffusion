module

public import QD.Defs.M1.Lattice

/-!
# Library: the `ℓ^∞` distance of sites is symmetric
-/

public section

namespace QD.Lib.SupDist

/-- `|x - y|_∞ = |y - x|_∞`. -/
lemma supDist_comm (x y : Fin 3 → ℤ) : supDist x y = supDist y x := by
  unfold supDist
  exact Finset.sup_congr rfl fun i _ => by omega

end QD.Lib.SupDist
