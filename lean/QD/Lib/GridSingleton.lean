module

public import QD.Defs.M3.Band
public import QD.Defs.M6.Profiles
public import QD.Lib.Walk

/-!
# Library: the singleton grid has diameter `0`

(Moved from the proof of Lemma 10.7, for the proof of Proposition 12.4.)
-/

public section

open scoped Matrix

namespace QD.Lib.GridSingleton

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The singleton grid has diameter `0`. -/
lemma gridDiameter_singletonGrid : M3.gridDiameter (M6.singletonGrid Λ) = 0 := by
  unfold M3.gridDiameter M6.singletonGrid
  rw [Finpartition.parts_bot]
  refine le_antisymm (Finset.sup_le fun Q hQ => ?_) (Nat.zero_le _)
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hQ
  simp [Lib.Walk.supDist_self]

end QD.Lib.GridSingleton
