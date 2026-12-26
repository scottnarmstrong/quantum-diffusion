module

public import QD.Defs.M1.Lattice

/-!
# Claim `ExistNNRange` (nearest neighbours are at `ℓ^∞` distance one): the exact statement
-/

@[expose] public section

namespace QD.ExistNNRange

/-- **Claim `ExistNNRange`**, §1.2 (nearest neighbours: `|x - y| = 1`) with
§6.6 (range in the `ℓ^∞` distance): a nearest-neighbour bond has `ℓ^∞` length one, so an orbital matrix
of range one in the sense of `QD.IsRangeOne` (blocks only at sites and on nearest-neighbour bonds) has range one in the sense of
`QD.OrbHasRange 1` (blocks vanish at `ℓ^∞` distance `> 1`).

Clause map: `QD.IsNNBond x y → QD.supDist x y = 1` (stronger than the `≤ 1` of the `x ≠ y` as well).

Uses: Lemma 6.14 (Lemma 6.12: the inverses are read with `OrbHasRange`, their inputs with `IsRangeOne`), and every
statement that passes a range-one input to a lemma stated with the `ℓ^∞` range.

Words of the justification: one coordinate differs by one, the others agree. -/
def Stmt : Prop :=
  ∀ x y : Fin 3 → ℤ, IsNNBond x y → supDist x y = 1

end QD.ExistNNRange
