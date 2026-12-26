module

public import QD.Defs.M1.Shifted
public import QD.Lib.MatrixBasics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Library: transposition of complex matrices

The operator norm is unchanged by transposition, and the walk kernel `K_t = (λ - tS)⁻¹` of a symmetric walk is symmetric.
General forms of `QD.Continuation.norm_transpose` (`QD/Proofs/Continuation/Forms.lean`) and
`QD.M6Rows.transpose_walkKernel` (`QD/Proofs/M6Rows/Kernel.lean`), for Lemma 14.16.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.TransposeBasics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖Aᵀ‖ = ‖A‖` for the operator norm. -/
lemma norm_transpose_eq (A : Matrix n n ℂ) : ‖Aᵀ‖ = ‖A‖ := by
  refine le_antisymm (QD.Lib.MatrixBasics.norm_transpose_le_self A) ?_
  have h := QD.Lib.MatrixBasics.norm_transpose_le_self Aᵀ
  rwa [transpose_transpose] at h

/-- For a symmetric walk the walk kernel is symmetric. -/
lemma walkKernel_transpose {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S) (s : ℝ) (m₁ m₂ : ℂ) :
    (walkKernel S s m₁ m₂)ᵀ = walkKernel S s m₁ m₂ := by
  rw [walkKernel, transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_smul, transpose_one, hS]

end QD.Lib.TransposeBasics
