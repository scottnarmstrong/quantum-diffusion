module

public import QD.Statements.M3.M2Locality
public import QD.Proofs.M6Relative.GenericCuts
public import QD.Proofs.M6Relative.GenericJac
public import QD.Proofs.M6Relative.CentredBoxes
public import QD.Proofs.M6Relative.Start

/-!
# Lemma 10.7 at `η = 0`, Step 3: Lemma 7.10 for the coefficients of `𝒞_{τ'}` at one time (proof of Lemma 10.7)

"We apply Lemma 7.10. If the absolute block sums in both orientations of `G` outside distance `r` are at most
`W^{-N}`, the coefficients from a single group are supported, up to an error `W^{-N_0}`, within distance `Cr(1 + log W)^C` of its
chosen site in both indices."

`real_local`: Lemma 7.10 at `E₁ = E₂ = E`, `η = 0`, `G₁ = G`, `G₂ = G^*` (upper and lower sign), the singleton grid and the
trace field `g` at both parameters. At `Δ = 0` the centering `α_{τ'}` vanishes, so the localized map is `M7.comparisonMap` and
its coefficients are `M7.comparisonNoise`, `M7.comparisonRootDrift` (with `Δ = 0`, `v_* = pairStar z`), as in `real_boxes`.
The conclusion is `LocNear` (`GenericCuts.lean`) with `D = C_p(b' + b_𝒬)(1 + log 𝖶)^C`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Relative

/-- **Lemma 7.10 for `𝒞_{τ'}` at `η = 0`**, at one time `s ≤ s'`, for the upper resolvent `G` of the trace field `g` and
its adjoint. -/
theorem real_local (hLoc : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b' : ℝ}
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K → ∀ E : ℝ, E ∈ Set.Icc a b' →
    ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian → ∀ bw : ℝ, 1 ≤ bw →
    IsPositiveBranch H' (walkMatrix cd Λ) s E g →
    matOpNorm (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) ≤ Wt ^ K →
    M3.HasBlockSumBandApprox bw (Wt ^ (-q)) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) →
    (∀ G' ∈ ({shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g, (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ} :
        Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      Lib.Locality.NormInv Wt K A (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx (walkMatrix cd Λ)))) →
    Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)
      (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ * cplx (walkMatrix cd Λ))) →
    Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (cplx (walkMatrix cd Λ) *
      twoRes (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ)) →
    ((1 - s' : ℝ) : ℂ) * pairStar ⟨E, 0⟩ ≠ 0 →
    matOpNorm (transformT (cellAverage (M6.singletonGrid Λ)) (1 - s') 0 (pairStar ⟨E, 0⟩)
      (M7.contPoint (walkMatrix cd Λ) s s' (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)
        (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ).1) ≤ Wt ^ K →
    Lib.Locality.NormInv Wt K A (1 + ((1 - s' : ℝ) : ℂ) • (continuation (walkMatrix cd Λ) (s' - s)
      (twoRes (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ) *
        (1 - cplx (walkMatrix cd Λ)))) →
    ∀ r : Root Λ,
      (∀ ι ∈ M7.directionSet r, LocNear (Cp * (bw + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt) ^ C)
        (Wt ^ (-p)) r.site.1 (M7.comparisonNoise (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0
          (pairStar ⟨E, 0⟩) s s' (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)
          (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ ι)) ∧
      LocNear (Cp * (bw + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt) ^ C) (Wt ^ (-p)) r.site.1
        (M7.comparisonRootDrift (walkMatrix cd Λ) (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) s s'
          (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g) (shiftedResolvent H' (walkMatrix cd Λ) s ⟨E, 0⟩ g)ᴴ r) := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := hLoc cstar hc0 hc1 a b' ha hab hb' K A hK hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, ?_⟩
  intro Wt hW n Λ hΛ cd hcd hdeg M hM hMW E hE s s' hs hss' hs' H' g hH bw hbw hbr hG hband hjac hR hR' hvs hT hU r
  have hr := h Wt hW n Λ hΛ cd hcd hdeg M hM hMW E E 0 hE hE le_rfl zero_le_one true false (by simp) s s' hs hss' hs'
    H' (fun _ => g) hH (M6.singletonGrid Λ) bw hbw
    (by rintro ζ (rfl | rfl) <;> exact ⟨Or.inr ⟨rfl, hbr⟩, hG, hband⟩) hjac hR hR' r
  have hΔ : specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩) = 0 := by
    rw [QD.Lib.SpecGapConj.specGap_conj, Complex.ofReal_zero]
  have h2 := hr.2 (by decide) (by
    change specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩) + ((1 - s' : ℝ) : ℂ) * pairStar ⟨E, 0⟩ ≠ 0
    rw [hΔ, zero_add]
    exact hvs) (by
    change matOpNorm (transformT (cellAverage (M6.singletonGrid Λ)) (1 - s') (specGap (⟨E, 0⟩ : ℂ) (conj ⟨E, 0⟩))
      (pairStar ⟨E, 0⟩) _) ≤ _
    rw [hΔ]
    exact hT)
  have h3 := h2.2.2 hU
  have hΔ2 : specGap (if true = true then (⟨E, 0⟩ : ℂ) else conj ⟨E, 0⟩) (if false = true then ⟨E, 0⟩ else conj ⟨E, 0⟩) = 0 := hΔ
  rw [hΔ2] at h3
  simp only [alphaTau, zero_div, zero_smul, sub_zero] at h3
  exact ⟨fun ι hι => h3.2.1 ι hι, h3.2.2⟩

end QD.M6Relative
