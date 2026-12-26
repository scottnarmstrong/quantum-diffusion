module

public import QD.Proofs.M6Relative.RealCuts
public import QD.Proofs.M6Relative.GenericHyps
public import QD.Proofs.M6Relative.CentredCond
public import QD.Proofs.M6Relative.RealStep5
public import QD.Lib.TimeBounds

/-!
# Lemma 10.7 at `η = 0`, Step 3: the hypotheses of `real_local` at one time from the closed conditions (proof of Lemma 10.7)

`real_locHyps`: at a time `t ≤ s' < 1` of a horizon `s'`, the hypotheses `LocHyps` of `real_local` at a scale `Wt` follow from
what the closed good set gives at `t`: the trace field `g` of `G` (`Setup.Base.solves`), the inverse `J` of the Jacobian with
`‖J‖ ≤ C` (`Setup.Base.invJ`, `normJ`), the distance `(1 - t)‖X⁺ - K_t‖ ≤ ε` (`matrixCond`), the closeness `|g - m| ≤ ε`
(`Setup.Base.close`), and the band approximation at the scale (`band_near` at `Wt = M`, `band_far` at `Wt = n + M`), with
`‖G‖ ≤ Wt^K` and `20 + C ≤ A ≤ Wt^K`. The `NormInv`s are `normInvs_real`; `‖T_{1-s'}‖ ≤ 2` is `norm_transformT_le` with
`‖diag(v - v_*)‖ ≤ ε` (`circ_diag_dist`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The hypotheses of `real_local`** at the scale `Wt` and one time `t ≤ s' < 1`, from the closed conditions. -/
theorem real_locHyps {cd : Cond} {S : Matrix Λ Λ ℝ} (hSd : walkMatrix cd Λ = S) (hS : ‖cplx S‖ ≤ 1)
    {E t s' ε C c Wt K A q bw : ℝ} (hE : E ^ 2 ≤ 4) (ht : 0 ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4) {H' G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {J : Matrix Λ Λ ℂ}
    (hGd : shiftedResolvent H' S t ⟨E, 0⟩ g = G) (hsol : ∀ x, g x = siteTrace G x)
    (hJ : (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx S)) * J = 1) (hJn : ‖J‖ ≤ C)
    (hd : (1 - t) * ‖twoRes G Gᴴ - walkKernel S t (mscBoundary E) (conj (mscBoundary E))‖ ≤ ε)
    (hclose : ∀ x, ‖g x - mscOf ⟨E, 0⟩‖ ≤ ε) (hε : ε ≤ 1 / 256) (hε0 : 0 ≤ ε) (hc : 0 < c) (hεc : ε ≤ c)
    (hv : c ≤ (pairStar ⟨E, 0⟩).re) (hv1 : ‖pairStar ⟨E, 0⟩‖ ≤ 1) (hG : ‖G‖ ≤ Wt ^ K) (hA : 20 + C ≤ A)
    (hW : A ≤ Wt ^ K) (hband : M3.HasBlockSumBandApprox bw (Wt ^ (-q)) G) :
    LocHyps cd Λ Wt K A q bw E t s' H' g := by
  subst hSd hGd
  have ht1 : t < 1 := lt_of_le_of_lt hts hs1
  obtain ⟨hX, hK⟩ := real_kernel hS hE ht ht1 hd
  obtain ⟨hjac, hc1, hc2, htr⟩ := normInvs_real hS ht hts hs1 hδH _ hJ hJn hX hK hε hε0 hA hW
  have hκ := (QD.Lib.TimeBounds.kappa_alpha_bounds (τ := 1 - s') (by linarith) hc (Δ := 0) (by simp) hv hv1).1
  have hQ : ‖cellAverage (M6.singletonGrid Λ)‖ ≤ 1 := by
    rw [cellAverage_singletonGrid]
    exact Lib.Coeff.norm_one_le
  have hdist := circ_diag_dist hsol hε0 hclose hQ
  have hT := (QD.Lib.TimeBounds.norm_transformT_le hc hεc hκ hdist).1
  have hC : 0 ≤ C := (norm_nonneg _).trans hJn
  refine ⟨hG, hband, hjac, hc1, hc2, ?_, htr⟩
  exact hT.trans (by linarith)

end QD.M6Relative
