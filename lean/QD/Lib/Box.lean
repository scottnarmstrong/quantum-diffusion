module

public import QD.Defs.M1.Lattice

/-!
# Library: membership in a box of sites
-/

public section

namespace QD.Lib.Box

/-- A site is in the box `box a b` when every coordinate is in the corresponding interval. -/
lemma mem_box_iff (a b z : Fin 3 → ℤ) : z ∈ box a b ↔ ∀ i, a i ≤ z i ∧ z i ≤ b i := by
  unfold box
  rw [Finset.mem_Icc]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

end QD.Lib.Box
