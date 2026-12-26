module

public import QD.Defs.M1.Matrices

/-!
# Library: zero row and column sums are preserved by finite sums

Moved unchanged from `Proofs/M2Entries.lean` (Corollary 6.11; also used for `M3RelincrementClaim`).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.ZeroSums

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Zero row and column sums are preserved by finite sums. -/
lemma hasZeroSums_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix σ σ ℂ) (h : ∀ i ∈ s, HasZeroSums (A i)) :
    HasZeroSums (∑ i ∈ s, A i) := by
  constructor
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1
  · rw [Matrix.vecMul_sum]
    exact Finset.sum_eq_zero fun i hi => (h i hi).2

end QD.Lib.ZeroSums
