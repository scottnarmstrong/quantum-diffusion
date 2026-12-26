module

public import QD.Defs.M11.Inputs

/-!
# Library: the restriction of the inputs to a set of sites (Lemma 16.4)

The lattice directions carried by a set of sites `S` (`dirIn`) and the inputs with all coordinates outside `S` set to zero
(`restr`), as in the independence clause of `QD.M11Inputs.Stmt`.
-/

@[expose] public section

namespace QD.Lib.InputRestr

variable {M : ℕ}

/-- The lattice directions carried by the set of sites `S` (the bond directions by both endpoints). -/
def dirIn (S : Set Site) : LatticeDirection M → Prop
  | .inl (x, _) => x ∈ S
  | .inr (.inl (p, _)) => p.1.1 ∈ S
  | .inr (.inr ((x, j), _)) => x ∈ S ∧ x + coordVec j ∈ S

open Classical in
/-- The inputs with all coordinates outside `S` set to zero. -/
noncomputable def restr (S : Set Site) (ω : Input M) : Input M :=
  (fun x j => if x ∈ S ∧ x + coordVec j ∈ S then ω.1 x j else 0, fun ι => if dirIn S ι then ω.2 ι else 0)

end QD.Lib.InputRestr
