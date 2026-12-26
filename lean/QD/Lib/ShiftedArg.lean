module

public import QD.Defs.M1.Shifted

/-!
# Library: the skew-adjoint part of the shifted argument `H' - z - (1 - s) diag(S g)` (§10.2)
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.ShiftedArg

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- For Hermitian `H'` the difference `A - Aᴴ` of the shifted argument is `-2i` times the diagonal of
`Im z + (1 - s) S (Im g)`. -/
lemma arg_sub_conj (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H'.IsHermitian)
    (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) :
    shiftedArg H' S s z g - (shiftedArg H' S s z g)ᴴ = (-(2 * Complex.I)) • orbDiag
      (fun x => ((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)) := by
  have him : ∀ x, ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
    intro x
    simp [Matrix.mulVec, dotProduct, cplx, Complex.im_sum, Complex.mul_im]
  have hd : (orbDiag (cplx S *ᵥ g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ
      = orbDiag (star (cplx S *ᵥ g)) := by
    unfold orbDiag
    rw [Matrix.diagonal_conjTranspose]
    rfl
  unfold shiftedArg
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
    hd]
  ext p r
  simp only [orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    Pi.star_apply, smul_eq_mul]
  by_cases h : p = r
  · subst h
    simp only [ite_true]
    have h1 := Complex.sub_conj z
    have h2 := Complex.sub_conj ((cplx S *ᵥ g) p.1)
    rw [him] at h2
    rw [← starRingEnd_apply, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal]
    push_cast at h1 h2 ⊢
    linear_combination -h1 - (1 - (s : ℂ)) * h2
  · simp [h]

end QD.Lib.ShiftedArg
