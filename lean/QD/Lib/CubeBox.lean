module

public import QD.Defs.M1.Lattice

/-!
# Library: a cube of positive side is a box
-/

public section

namespace QD.Lib.CubeBox

/-- A cube of positive side is a box. -/
lemma isBox_of_isCubeOfSide {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) (hn : 1 ≤ n) : IsBox Λ := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨fun i => a i + 1, fun i => a i + n, fun i => ?_, rfl⟩
  have : (1 : ℤ) ≤ n := by exact_mod_cast hn
  simp only
  linarith

end QD.Lib.CubeBox
