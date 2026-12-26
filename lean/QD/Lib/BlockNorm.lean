module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the operator norm of a block

A block `Z_{xy}` of an orbital matrix has operator norm at most that of `Z`, since it is `J_x^* Z J_y` for the isometric
inclusions `J_x` of the fibres.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- A block has norm at most the norm of the matrix. -/
lemma norm_block_le (A : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : ‖block A x y‖ ≤ ‖A‖ := by
  set J : σ → Matrix (σ × Fin M) (Fin M) ℂ := fun z => Matrix.of fun p a => if p = (z, a) then 1 else 0 with hJ
  have hJn : ∀ z, ‖J z‖ ≤ 1 := fun z => by
    have h1 : (J z)ᴴ * J z = 1 := by
      ext a b
      simp [hJ, Matrix.mul_apply, Matrix.one_apply, apply_ite, eq_comm]
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (J z)
    rw [h1] at h2
    have h3 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (J z)]
  have hb : block A x y = (J x)ᴴ * A * J y := by
    ext a b
    simp [hJ, block, Matrix.mul_apply, apply_ite]
  rw [hb]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) (hJn y) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one, Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (hJn x)

end QD.Lib
