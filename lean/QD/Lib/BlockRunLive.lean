module

public import QD.Lib.BlockRunGood

/-!
# Library: the conclusions of `M6ToStopClaim` give the basic conditions `Setup.Base` with `G` the resolvent and
`J = 𝓘`
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of `M6ToStopClaim` give the basic conditions, with `G` the resolvent and `J = 𝓘`.
-/
lemma base_of_stop (D : Setup Λ M) {t : ℝ} (ht1 : t ≤ 1) (htT : t ≤ D.T) (hT : 0 < 1 - D.T + D.z.im) (him : 0 ≤ D.z.im)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hbr : if 0 < D.z.im then IsUpperSolution H' D.S t D.z g else IsPositiveBranch H' D.S t D.z.re g)
    (hfloor : ∀ x, D.c * heightLength (1 - t) D.z.im ^ (-2 : ℝ) ≤
      D.z.im + (1 - t) * (D.S *ᵥ fun y => (g y).im) x)
    (hG : matOpNorm (shiftedResolvent H' D.S t D.z g) ≤ D.C * heightLength (1 - t) D.z.im ^ 2)
    (hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g) * cplx D.S)))
    (hJ : matOpNorm (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) +
      (1 - t) * matOpNorm (twoRes (shiftedResolvent H' D.S t D.z g) (shiftedResolvent H' D.S t D.z g)ᴴ) ≤ D.C)
    (hclose : ∀ x, ‖g x - D.m‖ ≤ D.ε) :
    D.Base t H' g (shiftedResolvent H' D.S t D.z g) (traceSolve D.S t (shiftedResolvent H' D.S t D.z g)) := by
  have hsol : SolvesShifted H' D.S t D.z g := by
    split_ifs at hbr with hη
    · exact hbr.2.1
    · have hz : D.z = (D.z.re : ℂ) := by
        refine Complex.ext rfl ?_
        simp only [Complex.ofReal_im]
        by_contra h
        exact hη (lt_of_le_of_ne him (Ne.symm h))
      rw [hz]
      exact hbr.2.1
  have hlen : D.len t = heightLength (1 - t) D.z.im := D.len_eq htT
  have hl0 : 0 < D.len t := D.len_pos hT t
  refine ⟨?_, hsol.2, fun hη => ?_, fun x => ?_, ?_, hclose, ?_, ?_⟩
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hsol.1)
  · simp only [hη, ↓reduceIte] at hbr
    exact hbr.2.2
  · have e : heightLength (1 - t) D.z.im ^ (-2 : ℝ) = (D.len t ^ 2)⁻¹ := by
      rw [← hlen, Real.rpow_neg hl0.le]
      norm_cast
    rw [← e]
    exact hfloor x
  · rw [hlen, ← QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    exact hG
  · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  · rw [← QD.Lib.BranchRegularity.matOpNorm_eq_norm]
    have h1 : 0 ≤ (1 - t) * matOpNorm (twoRes (shiftedResolvent H' D.S t D.z g)
        (shiftedResolvent H' D.S t D.z g)ᴴ) := by
      rw [QD.Lib.BranchRegularity.matOpNorm_eq_norm]
      exact mul_nonneg (sub_nonneg.2 ht1) (norm_nonneg _)
    linarith

end QD.Lib.BlockRun
