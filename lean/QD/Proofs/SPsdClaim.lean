module

public import QD.Statements.P1.SPsdClaim
public import QD.Lib.Walk
public import QD.Proofs.SPsdClaim.Form

/-!
# Text claim `SPsdClaim`: the lazy walk matrix is positive semidefinite

§1. Under (C3) the walk stays with probability at least `1/2`, its matrix is symmetric
with nonnegative entries and rows summing to one, hence `2S - 1` has nonnegative entries and `S` is positive semidefinite.
This is shown for the walk matrix of a finite set of sites and for the walk on `ℤ³`.
-/

public section

namespace QD.SPsdClaim

open QD.Lib.Walk

/-- **Text claim `SPsdClaim`**: the lazy walk matrix is positive semidefinite, on finite sets of sites and on `ℤ³`.
-/
theorem proof : QD.SPsdClaim.Stmt := by
  intro _ hcstar _ c hc hdeg Λ S
  have h0 : ∀ x j, 0 ≤ c x j := fun x j => hcstar.le.trans (hc x j)
  have hdiag : ∀ x : Λ, 1 / 2 ≤ S x x := half_le_walkMatrix_diag h0 hdeg
  have hnn : ∀ x y : Λ, 0 ≤ S x y := walkMatrix_nonneg h0 hdeg
  have hrow : ∀ x : Λ, ∑ y, S x y = 1 := walkMatrix_row_sum
  have hwdiag : ∀ x : Site, 1 / 2 ≤ walk c x x := by
    intro x
    rw [walk, ite_eq_left rfl]
    linarith [hdeg x]
  have hwnn : ∀ x y : Site, 0 ≤ walk c x y := by
    intro x y
    by_cases h : x = y
    · subst h
      exact le_trans (by norm_num) (hwdiag x)
    · rw [walk, ite_eq_right h]
      exact bond_nonneg h0 x y
  have hwsymm : ∀ x y : Site, walk c x y = walk c y x := by
    intro x y
    by_cases h : x = y
    · rw [h]
    · rw [walk, walk, ite_eq_right h, ite_eq_right (Ne.symm h), bond_comm]
  refine ⟨hdiag, hnn, hrow, ?_, hwdiag, hwnn, fun x => (hasSum_walk c x).tsum_eq, fun F f => ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun x y => (star_trivial _).trans (walkMatrix_symm y x)) fun f => ?_
    have h := quadForm_nonneg_of_lazy Finset.univ S walkMatrix_symm hnn (fun x => (hrow x).le) hdiag f
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, mul_assoc] using h
  · exact quadForm_nonneg_of_lazy F (walk c) hwsymm hwnn
      (fun x => sum_le_hasSum F (fun y _ => hwnn x y) (hasSum_walk c x)) hwdiag f

end QD.SPsdClaim
