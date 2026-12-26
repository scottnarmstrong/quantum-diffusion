module

public import QD.Defs.M2.Directions

/-!
# Library: the directions of a cube among the lattice directions

`QD.CubeDirection.toLattice` is injective, so the lattice Brownian family restricted to the directions of a cube is again a
Brownian family (§6.1).
-/

public section

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Distinct directions of a cube are distinct directions of the lattice. -/
lemma toLattice_injective : Function.Injective (CubeDirection.toLattice : CubeDirection Λ M → LatticeDirection M) := by
  rintro (⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, h⟩, r⟩ | ⟨⟨⟨x, i⟩, h⟩, a, b, r⟩)
    (⟨x', a'⟩ | ⟨⟨⟨x', a', b'⟩, h'⟩, r'⟩ | ⟨⟨⟨x', i'⟩, h'⟩, a', b', r'⟩) hyp <;>
    simp [CubeDirection.toLattice] at hyp ⊢
  all_goals exact hyp

end QD.Lib
