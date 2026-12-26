module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Library: a symmetric real matrix with a nonnegative quadratic form is positive semidefinite

Used for diffusion matrices `𝒟(s)` (Proposition 22.3, proof of Proposition 22.2) and in Proposition
3.8
(`QD.Preparations.posSemidef_of_isSymm`), here for any finite index type.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.SymmPosSemidef

variable {n : Type*} [Fintype n]

/-- A symmetric real matrix with `0 ≤ ξ ⬝ᵥ A ξ` for every `ξ` is positive semidefinite. -/
lemma posSemidef_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) (h : ∀ ξ : n → ℝ, 0 ≤ ξ ⬝ᵥ (A *ᵥ ξ)) :
    A.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  · rw [star_trivial]
    exact h x

end QD.Lib.SymmPosSemidef
