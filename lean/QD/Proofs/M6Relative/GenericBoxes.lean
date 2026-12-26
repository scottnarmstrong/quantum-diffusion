module

public import QD.Lib.Coeff
public import QD.Defs.M3.Increments

/-!
# Lemma 10.7, Step 2 (generic, for `C°` and `𝒞`): the coefficients of a box (proof of Lemma 10.7)

The coefficients of a box `b` (the noise in the directions whose root lies in `b`, the drift summed over the roots of `b`) are
those over the set of roots `𝒮_b = {r | box r = b}`: the variance of the box-restricted noise is at most the square of its
concatenation norm over `𝒮_b` (`box_var_le`), and the box drift written with `Matrix.of.symm` is the summed root drift
(`box_drift_eq`). Both are read by `box_increments` (`RealMax.lean`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.Coeff

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The variance of the box-restricted noise is at most the square of the concatenation norm over the roots of the box. -/
lemma box_var_le {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) {N : CubeDirection Λ M → Matrix Λ Λ ℂ}
    {c : ℝ} (h : cnorm (onRoots (Finset.univ.filter (fun r => box r = b)) N) ≤ c) :
    familyVariance (fun ι => (Matrix.of (if box ι.root = b then Matrix.of.symm (N ι) else 0) : Matrix Λ Λ ℂ)) ≤ c ^ 2 := by
  have e : (fun ι => (Matrix.of (if box ι.root = b then Matrix.of.symm (N ι) else 0) : Matrix Λ Λ ℂ)) =
      onRoots (Finset.univ.filter (fun r => box r = b)) N := by
    funext ι
    unfold onRoots
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl
  rw [e]
  exact familyVariance_le_of_cnorm h

/-- The box drift, a sum of root drifts written as functions, is the summed root drift. -/
lemma box_drift_eq {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) (D : Root Λ → Matrix Λ Λ ℂ) :
    (Matrix.of (∑ r ∈ Finset.univ.filter (fun r => box r = b), Matrix.of.symm (D r)) : Matrix Λ Λ ℂ) =
      ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r := by
  ext x y
  simp only [Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply]
  rfl

end QD.M6Relative
