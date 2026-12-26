module

public import QD.Lib.Split
public import QD.Defs.Model.Semicircle

/-!
# Library: small facts on displacements and imaginary parts
-/

public section

open scoped Matrix

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma orbDisplaceNorm_add (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    orbDisplaceNorm γ k (X + Y) = orbDisplaceNorm γ k X + orbDisplaceNorm γ k Y := by
  ext p q
  simp only [Matrix.add_apply, Lib.orbDisplaceNorm_apply]
  ring

lemma multiIndexAbs_add (j k : Fin 3 → ℕ) : multiIndexAbs (j + k) = multiIndexAbs j + multiIndexAbs k :=
  Finset.sum_add_distrib

/-- The diagonal entries of the imaginary part of a matrix are the imaginary parts of its diagonal entries. -/
lemma matImPart_diag (A : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) : matImPart A a a = ((A a a).im : ℂ) := by
  rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.sub_conj,
    smul_eq_mul]
  push_cast
  field_simp

end QD.Lib
