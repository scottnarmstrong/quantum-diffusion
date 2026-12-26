module

public import QD.Defs.M2.Displacement
public import QD.Lib.MatrixNorms

/-!
# Library: the variance of a family of `1 × 1` matrices

`𝒱(b) ≤ ∑_i |b_i|²` for a family of scalars `b_i` seen as `1 × 1` matrices; used for the maximal inequality applied to each
entry of a matrix martingale.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib

/-- The variance of a family of `1 × 1` matrices. -/
lemma familyVariance_scalar_le {κ : Type*} [Fintype κ] (b : κ → ℂ) :
    familyVariance (fun i => (Matrix.of fun _ _ => b i : Matrix (Fin 1) (Fin 1) ℂ)) ≤ ∑ i, ‖b i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ X : Matrix (Fin 1) (Fin 1) ℂ, X 0 0 = ((∑ i, ‖b i‖ ^ 2 : ℝ) : ℂ) → ‖X‖ ≤ ∑ i, ‖b i‖ ^ 2 := by
    intro X hX
    refine le_of_sq_le_sq ((QD.Lib.MatrixNorms.norm_sq_le_sum X).trans_eq ?_) h0
    simp only [Fin.sum_univ_one, hX, Complex.norm_real, Real.norm_of_nonneg h0]
  refine max_le (key _ ?_) (key _ ?_)
  · rw [Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.mul_conj', Complex.ofReal_pow]
  · rw [Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_pow]

end QD.Lib
