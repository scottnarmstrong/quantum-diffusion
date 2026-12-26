module

public import QD.Lib.M9FullCore.SubChange

/-!
# Lemma 14.20: the hypotheses of Lemma 14.19 on a subcube at `z₀ = E` (Step 1)

proof of Lemma 14.20: "On this intersection Lemma 14.17 and Lemma 14.18 apply on each subcube, with the
precision required by both uses of Lemma 14.19. Use Lemma 14.19 on the subcubes to pass to `E + iJ^{-10}`".
`change_hyps_sub` turns the instantiated conclusions of Lemma 14.17 (block profile, `Im G_{xx} ⪰ J^{-γ₁}`, the normalized
errors between the branch of `H` and that of `H - V`), of Lemma 14.16 (`CorrEv`: the normalized errors of `H - V`) and of
Lemma 14.18 (`(G2)`, displacement, tails) into the hypotheses of Lemma 14.19 at `z₀ = E` with `C₁ = 1`, written with the
parameter function `mOf` of that statement.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The hypotheses of Lemma 14.19 on a subcube at `z₀ = E`, `C₁ = 1`.** -/
theorem change_hyps_sub {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s τ J E Cpr qMid γ₁ Cemp a ε ε₁ ε₂
    u r₁ tl : ℝ} {g gt : Λ → ℂ} {𝒢 : Finpartition Λ} (hτ : 0 ≤ τ) (hg : IsPositiveBranch H S s E g)
    (hblk : ∀ x y : Λ, matOpNorm (block (shiftedResolvent H S s (E : ℂ) g) x y) ≤ J ^ γ₁ * profile Cpr qMid J x.1 y.1)
    (him : ∀ x : Λ, Matrix.PosSemidef (matImPart (block (shiftedResolvent H S s (E : ℂ) g) x x) -
      ((J ^ (-γ₁) : ℝ) : ℂ) • 1))
    (hR1 : τ * matOpNorm (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ -
      twoRes (shiftedResolvent (H - V) S s (E : ℂ) gt) (shiftedResolvent (H - V) S s (E : ℂ) gt)ᴴ) ≤ u)
    (hR2 : τ * matOpNorm (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g) -
      twoRes (shiftedResolvent (H - V) S s (E : ℂ) gt) (shiftedResolvent (H - V) S s (E : ℂ) gt)) ≤ u)
    (hC1 : τ * matOpNorm (twoRes (shiftedResolvent (H - V) S s (E : ℂ) gt) (shiftedResolvent (H - V) S s (E : ℂ) gt)ᴴ -
      walkKernel S s (mscBoundary E) (starRingEnd ℂ (mscBoundary E))) ≤ ε₁)
    (hC2 : τ * matOpNorm (twoRes (shiftedResolvent (H - V) S s (E : ℂ) gt) (shiftedResolvent (H - V) S s (E : ℂ) gt) -
      walkKernel S s (mscBoundary E) (mscBoundary E)) ≤ ε₂)
    (hε1 : u + ε₁ ≤ ε) (hε2 : u + ε₂ ≤ ε)
    (hG2 : RegularG2 S Cemp J E a H g) (hℓ : 0 < ellOf J) (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢) (ha : a ≤ ε)
    (hdisp : ∀ k : Fin 3, displacementError τ 0 k (twoRes (shiftedResolvent H S s (E : ℂ) g)
      (shiftedResolvent H S s (E : ℂ) g)ᴴ) (walkKernel S s (mscBoundary E) (starRingEnd ℂ (mscBoundary E))) ≤ 1)
    (htail : BlockTailsAtMost r₁ tl (shiftedResolvent H S s (E : ℂ) g)) :
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let G₀ := shiftedResolvent H S s (E : ℂ) g
    M4.IsStabilityBranch H S s (E : ℂ) g ∧
    (∀ x y : Λ, matOpNorm (block G₀ x y) ≤ 1 * J ^ γ₁ * profile Cpr qMid J x.1 y.1) ∧
    (∀ x : Λ, Matrix.PosSemidef (matImPart (block G₀ x x) - (((1⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1)) ∧
    τ * matOpNorm (twoRes G₀ G₀ᴴ - walkKernel S s (mOf (E : ℂ)) (starRingEnd ℂ (mOf (E : ℂ)))) ≤ ε ∧
    τ * matOpNorm (twoRes G₀ G₀ - walkKernel S s (mOf (E : ℂ)) (mOf (E : ℂ))) ≤ ε ∧
    (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mOf (E : ℂ)) ≤ ε) ∧
    (∀ k, displacementError τ (E : ℂ).im k (twoRes G₀ G₀ᴴ)
      (walkKernel S s (mOf (E : ℂ)) (starRingEnd ℂ (mOf (E : ℂ)))) ≤ 1) ∧
    BlockTailsAtMost r₁ tl G₀ := by
  intro mOf G₀
  have hm : mOf (E : ℂ) = mscBoundary E := mOf_real E
  rw [hm, Complex.ofReal_im]
  have hb : ∀ x y : Λ, matOpNorm (block G₀ x y) ≤ 1 * J ^ γ₁ * profile Cpr qMid J x.1 y.1 := fun x y => by
    rw [one_mul]
    exact hblk x y
  have hi : ∀ x : Λ, Matrix.PosSemidef (matImPart (block G₀ x x) - (((1⁻¹ * J ^ (-γ₁)) : ℝ) : ℂ) • 1) := fun x => by
    rw [inv_one, one_mul]
    exact him x
  exact ⟨isStabilityBranch_real hg, hb, hi, (tau_err_le hτ hR1 hC1).trans hε1, (tau_err_le hτ hR2 hC2).trans hε2,
    fun Q hQ => (rms_cells_le hG2 hℓ h𝒢 Q hQ).trans ha, hdisp, htail⟩

end QD.Lib.M9FullCore
