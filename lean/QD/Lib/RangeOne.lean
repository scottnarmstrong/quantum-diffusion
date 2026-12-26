module

public import QD.Defs.M1.Walk
public import QD.Defs.M2.Directions
public import QD.Lib.MatrixNorms

/-!
# Library: a real combination of the Brownian directions has range one

Each direction `V_ι` is supported on one site or one nearest-neighbour bond, so every real combination
`∑ ι, v ι • V_ι` vanishes between distinct sites that are not nearest neighbours (`IsRangeOne`).
(Moved from the proof of `M6TraceClaim`, where the combination is its `input S v`.)
-/

public section

open scoped Matrix

namespace QD.Lib.RangeOne

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A real combination of the directions has range one. -/
lemma isRangeOne_sum_direction (S : Matrix Λ Λ ℝ) (v : CubeDirection Λ M → ℝ) :
    IsRangeOne (∑ ι : CubeDirection Λ M, (v ι : ℂ) • direction S ι) := by
  intro x y hxy hnn
  ext i j
  change (∑ ι : CubeDirection Λ M, (v ι : ℂ) • direction S ι) (x, i) (y, j) = 0
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun ι _ => ?_
  have h0 : direction S ι (x, i) (y, j) = 0 := by
    by_contra hne
    have h1 := QD.Lib.MatrixNorms.direction_support S ι (x, i) (y, j) hne
    have hb : ∀ β : BondIndex Λ, IsNNBond β.1.1.1 β.upper.1 ∧ IsNNBond β.upper.1 β.1.1.1 := by
      intro β
      have e : β.upper.1 = β.1.1.1 + coordVec β.1.2 := rfl
      rw [e]
      constructor <;>
        · unfold IsNNBond
          simp [coordVec, Pi.single_apply, apply_ite Int.natAbs]
    revert h1
    cases ι.root with
    | inl w => exact fun h1 => hxy (h1.1.trans h1.2.symm)
    | inr β =>
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have e1 : x = β.1.1 := h1
        have e2 : y = β.upper := h2
        exact hnn (e1 ▸ e2 ▸ (hb β).1)
      · have e1 : x = β.upper := h1
        have e2 : y = β.1.1 := h2
        exact hnn (e1 ▸ e2 ▸ (hb β).2)
  rw [Matrix.smul_apply, h0, smul_zero]

end QD.Lib.RangeOne
