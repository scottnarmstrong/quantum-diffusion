module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Library: the form of the imaginary part of a matrix

The real part of the quadratic form of `Im B = (B - Bᴴ)/(2i)` is the imaginary part of the quadratic form of `B`. For any finite
index type; used by the proof of `LagEventClaim`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.FormImPart

variable {n : Type*} [Fintype n]

/-- The real part of the form of `Im B` is the imaginary part of the form of `B`. -/
lemma re_form_matImPart (B : Matrix n n ℂ) (u : n → ℂ) :
    (star u ⬝ᵥ (matImPart B *ᵥ u)).re = (star u ⬝ᵥ (B *ᵥ u)).im := by
  have hstar : star u ⬝ᵥ (Bᴴ *ᵥ u) = conj (star u ⬝ᵥ (B *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    exact Matrix.star_dotProduct _ _
  have him : star u ⬝ᵥ (matImPart B *ᵥ u) = (((star u ⬝ᵥ (B *ᵥ u)).im : ℝ) : ℂ) := by
    rw [matImPart, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, hstar, Complex.sub_conj,
      smul_eq_mul]
    push_cast
    field_simp
  rw [him, Complex.ofReal_re]

end QD.Lib.FormImPart
