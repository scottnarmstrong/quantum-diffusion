module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the operator norm of the imaginary part of a matrix
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.MatImPart

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm of the imaginary part is at most the norm. -/
lemma norm_matImPart_le (A : Matrix n n ℂ) : ‖matImPart A‖ ≤ ‖A‖ := by
  have h2 : ‖(2 * Complex.I)⁻¹‖ = 2⁻¹ := by simp
  have h3 : ‖Aᴴ‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
  rw [matImPart, norm_smul, h2]
  have := norm_sub_le A Aᴴ
  linarith

end QD.Lib.MatImPart
