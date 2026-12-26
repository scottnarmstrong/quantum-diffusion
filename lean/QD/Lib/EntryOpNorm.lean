module

public import QD.Lib.L1Shells

/-!
# Library: an entry of a square matrix is at most its operator norm

`|A_{ij}| ≤ ‖A‖` for the operator norm `matOpNorm` on Euclidean space: the entry is a coordinate of the column `A e_j`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.EntryOpNorm

/-- **An entry is at most the operator norm.** -/
lemma norm_entry_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ matOpNorm A := by
  have h := QD.Lib.L1Shells.vecNorm2_mulVec_le A (Pi.single j 1)
  have h1 : vecNorm2 (Pi.single j (1 : ℂ) : n → ℂ) = 1 := by
    rw [QD.Lib.L1Shells.vecNorm2_eq_norm, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have h2 : ‖A i j‖ ≤ vecNorm2 (A *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_single_one, QD.Lib.L1Shells.vecNorm2_eq_norm]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (A.col j)) i
  rw [h1, mul_one] at h
  exact h2.trans h

end QD.Lib.EntryOpNorm
