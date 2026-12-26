module

public import QD.Lib.Walk

/-!
# Library: a symmetric stochastic matrix of range one on the sites

The properties of the walk matrix `S` of §3.1 that sums over boxes use (nonnegative entries,
symmetry, unit row sums, range one in the `ℓ^∞` distance), and the fact that `QD.walkMatrix` has them under (C3).
Proposition 11.7 uses them for "Sum using the unit column sums and the range of `S`" (proof of Proposition 11.7).
-/

public section

namespace QD.Lib.RangeWalk

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A symmetric stochastic matrix of range one on the sites of `Λ`. -/
structure IsRangeWalk (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  range : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1

/-- The walk matrix of a set of sites is one, under (C3). -/
lemma isRangeWalk_walkMatrix (c : Cond) (h : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    IsRangeWalk (walkMatrix c Λ) :=
  ⟨QD.Lib.Walk.walkMatrix_nonneg h hdeg, QD.Lib.Walk.walkMatrix_symm, QD.Lib.Walk.walkMatrix_row_sum,
    QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero⟩

end QD.Lib.RangeWalk
