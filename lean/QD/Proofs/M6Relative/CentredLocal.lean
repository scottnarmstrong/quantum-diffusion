module

public import QD.Statements.M3.M2Locality
public import QD.Proofs.M6Relative.GenericCuts
public import QD.Proofs.M6Relative.GenericJac
public import QD.Proofs.M6Relative.CentredBoxes

/-!
# Lemma 10.7, Step 3 for `C°_{τ'}`: Lemma 7.10 at one time (proof of Lemma 10.7)

"We apply Lemma 7.10. If the absolute block sums in both orientations of `G` outside distance `r` are at most
`W^{-N}`, the coefficients from a single group are supported, up to an error `W^{-N_0}`, within distance `Cr(1 + log W)^C` of its
chosen site in both indices."

`circ_local`: Lemma 7.10 at `E₁ = E₂ = Re z`, `η = Im z`, `G₁ = G`, `G₂ = G^*` (`up₁ = true`, `up₂ = false`), the trace field
`g` at both parameters, any grid `𝒢`. Its second component (`up₁ ≠ up₂`) localizes the noise and drift coefficients of
`C°_{τ'}` (`M7.centredCircNoise`, `M7.centredCircRootDrift` with `Δ = specGap z z̄`, `v_* = pairStar z`), the forms of `noiseAt`,
`rootDriftAt`. The conclusion is `LocNear` (`GenericCuts.lean`) with `D = C_p(b' + b_𝒬)(1 + log 𝖶)^C`; the `NormInv` of
`1 + τ'𝒴(1 - S)` (needed only for `𝒞`) is not assumed.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The branch of the path (an upper solution at `η > 0`, the positive branch at `η = 0`) is a stability branch. -/
lemma stabilityBranch_of_if {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} {g : Λ → ℂ}
    (hη0 : 0 ≤ z.im) (hbr : if 0 < z.im then IsUpperSolution H S t z g else IsPositiveBranch H S t z.re g) :
    M4.IsStabilityBranch H S t z g := by
  by_cases h : 0 < z.im
  · simp only [h, ↓reduceIte] at hbr
    exact Or.inl hbr
  · simp only [h, ↓reduceIte] at hbr
    exact Or.inr ⟨le_antisymm (not_lt.1 h) hη0, hbr⟩

/-- **Lemma 7.10 for `C°_{τ'}`** at one time `s ≤ s'`, for the resolvent `G` of the trace field `g` at `z` and its
adjoint. -/
theorem circ_local (hLoc : QD.M2Locality.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b' : ℝ}
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {p : ℝ} (hp : 0 < p) :
    ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧ ∀ Wt : ℝ, 2 ≤ Wt →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K → ∀ (𝒢 : Finpartition Λ) (z : ℂ), z.re ∈ Set.Icc a b' → 0 ≤ z.im → z.im ≤ 1 →
    ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
    ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian → ∀ bw : ℝ, 1 ≤ bw →
    M4.IsStabilityBranch H' (walkMatrix cd Λ) s z g →
    matOpNorm (shiftedResolvent H' (walkMatrix cd Λ) s z g) ≤ Wt ^ K →
    M3.HasBlockSumBandApprox bw (Wt ^ (-q)) (shiftedResolvent H' (walkMatrix cd Λ) s z g) →
    (∀ G' ∈ ({shiftedResolvent H' (walkMatrix cd Λ) s z g, (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ} :
        Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      Lib.Locality.NormInv Wt K A (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx (walkMatrix cd Λ)))) →
    Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix cd Λ) s z g)
      (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ * cplx (walkMatrix cd Λ))) →
    Lib.Locality.NormInv Wt K A (1 - ((s' - s : ℝ) : ℂ) • (cplx (walkMatrix cd Λ) *
      twoRes (shiftedResolvent H' (walkMatrix cd Λ) s z g) (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ)) →
    specGap z (conj z) + ((1 - s' : ℝ) : ℂ) * pairStar z ≠ 0 →
    matOpNorm (transformT (cellAverage 𝒢) (1 - s') (specGap z (conj z)) (pairStar z)
      (M7.contPoint (walkMatrix cd Λ) s s' (shiftedResolvent H' (walkMatrix cd Λ) s z g)
        (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ).1) ≤ Wt ^ K →
    ∀ r : Root Λ,
      (∀ ι ∈ M7.directionSet r, LocNear (Cp * (bw + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C)
        (Wt ^ (-p)) r.site.1 (M7.centredCircNoise (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z))
          (pairStar z) s s' (shiftedResolvent H' (walkMatrix cd Λ) s z g)
          (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ ι)) ∧
      LocNear (Cp * (bw + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C) (Wt ^ (-p)) r.site.1
        (M7.centredCircRootDrift (walkMatrix cd Λ) (cellAverage 𝒢) (specGap z (conj z)) (pairStar z) s s'
          (shiftedResolvent H' (walkMatrix cd Λ) s z g) (shiftedResolvent H' (walkMatrix cd Λ) s z g)ᴴ r) := by
  obtain ⟨q, hq, Cp, C, hCp, hC, h⟩ := hLoc cstar hc0 hc1 a b' ha hab hb' K A hK hA p hp
  refine ⟨q, hq, Cp, C, hCp, hC, ?_⟩
  intro Wt hW n Λ hΛ cd hcd hdeg M hM hMW 𝒢 z hzre hη0 hη1 s s' hs hss' hs' H' g hH bw hbw hbr hG hband hjac hR hR'
    hvs hT r
  have hr := h Wt hW n Λ hΛ cd hcd hdeg M hM hMW z.re z.re z.im hzre hzre hη0 hη1 true false (by simp) s s' hs hss' hs'
    H' (fun _ => g) hH 𝒢 bw hbw
    (by rintro ζ (rfl | rfl) <;> exact ⟨hbr, hG, hband⟩) hjac hR hR' r
  have h2 := hr.2 (by decide) hvs hT
  exact ⟨fun ι hι => h2.1 ι hι, h2.2.1⟩

end QD.M6Relative
