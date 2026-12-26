module

public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Ito
public import QD.Lib.ModDirection
public import QD.Lib.ContinuationMap

/-!
# Library: at a real energy the conjugate solves the shifted equation
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.SolvesConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The lower resolvent is the adjoint one: the solution at the conjugate parameter. -/
lemma shiftedArg_conjTranspose (S : Matrix Λ Λ ℝ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (z : ℂ) (g : Λ → ℂ) :
    (shiftedArg H S t z g)ᴴ = shiftedArg H S t (conj z) (fun x => conj (g x)) := by
  have e : (fun x => conj (g x)) = star g := rfl
  rw [e, shiftedArg, shiftedArg, QD.Lib.cplx_mulVec_star, QD.Lib.orbDiag_star, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq,
    Complex.star_def, Complex.conj_ofReal]

lemma solves_conj (S : Matrix Λ Λ ℝ) (t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (z : ℂ) (g : Λ → ℂ) (hA : IsUnit (shiftedArg H S t z g))
    (hfix : g = siteTraces (shiftedResolvent H S t z g))
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S))) :
    IsUnit (shiftedArg H S t (conj z) (fun x => conj (g x))) ∧
      (fun x => conj (g x)) = siteTraces (shiftedResolvent H S t (conj z) (fun x => conj (g x))) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) •
        (twoRes (shiftedResolvent H S t (conj z) (fun x => conj (g x)))
          (shiftedResolvent H S t (conj z) (fun x => conj (g x))) * cplx S)) := by
  have e : shiftedResolvent H S t (conj z) (fun x => conj (g x)) = (shiftedResolvent H S t z g)ᴴ := by
    rw [shiftedResolvent, shiftedResolvent, ← shiftedArg_conjTranspose S t H hH, Matrix.conjTranspose_nonsing_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [← shiftedArg_conjTranspose S t H hH]
    exact hA.star
  · rw [e, QD.Lib.siteTraces_conjTranspose, ← hfix]
    rfl
  · rw [e]
    exact QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose S _ hJ

end QD.Lib.SolvesConj
