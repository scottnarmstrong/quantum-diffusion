module

public import QD.Defs.Model.Semicircle

/-!
# The imaginary part of a congruence

`Im (Yᴴ A Y) = Yᴴ (Im A) Y` for a rectangular `Y`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.ImPartSandwich

/-- The imaginary part commutes with a congruence by a rectangular matrix. -/
lemma matImPart_sandwich {n m : Type*} [Fintype n] (Y : Matrix n m ℂ) (A : Matrix n n ℂ) :
    matImPart (Yᴴ * A * Y) = Yᴴ * matImPart A * Y := by
  simp only [matImPart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end QD.Lib.ImPartSandwich
