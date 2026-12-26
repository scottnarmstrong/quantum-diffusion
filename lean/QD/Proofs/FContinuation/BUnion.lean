module

public import QD.Proofs.FContinuation.BErrUnion
public import QD.Proofs.FContinuation.BUnits
public import QD.Proofs.FContinuation.AInterval

/-!
# Proposition 11.5, part (b): the union over the doubling intervals, times and pairs of parameters

proof of Proposition 11.5. Clause (b) of the statement (`bOk`) is the three error bounds (`bErr`,
`partB_err_union`) together with the continuation inverses and, at a real parameter, the two transfers. On the event the inverses
exist by `M7aInversesClaim` (`b_units`); the transfer of the data at `s₂` is a hypothesis of the statement at `t = s₂`. So the
failure event of (b) is contained in that of the error bounds (`partB_union`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The clause (b) of the statement for the pair `(z₁, z₂)` and the times `s₁ ≤ s₂`, read on the resolvents `G` and the
trace fields `g` of one path, with the error `e = h_a^{-0.2}`. -/
def bOk (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (η : ℝ) (z₁ z₂ : ℂ)
    (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℂ → ℝ≥0 → Λ → ℂ) (s₁ s₂ : ℝ≥0) (e : ℝ) : Prop :=
  let Xo := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)ᴴ
  let Xs := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)
  let v := fun t : ℝ≥0 => traceGap (g z₁ t) fun x => conj (g z₂ t x)
  IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xo s₁ * cplx S)) ∧ IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xs s₁ * cplx S)) ∧
  M7.contErrorSame S s₂ s₁ η (Xs s₂) (Xs s₁) ≤ e ∧
  M7.contErrorOpp S 𝒬 s₂ s₁ (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (mscF z₁) (mscLowF z₂))
      (v s₂) (Xo s₂) (v s₁) (Xo s₁) ≤ ENNReal.ofReal e ∧
  (η = 0 →
    IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (Xo s₂ * (1 - cplx S))) ∧
    IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (continuation S (s₂ - s₁) (Xo s₁) * (1 - cplx S))) ∧
    M7.realDataDiff S 𝒬 (1 - s₂) (vStarPair (mscF z₁) (mscLowF z₂)) (v s₂) (Xo s₂) (v s₁)
        (continuation S (s₂ - s₁) (Xo s₁)) ≤ ENNReal.ofReal e)

/-- Clause (b) from the inverses and the error bounds. -/
lemma bOk_of {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ : ℝ≥0} {e : ℝ}
    (u1 : IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ * cplx S)))
    (u2 : IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (twoRes (G z₁ s₁) (G z₂ s₁) * cplx S)))
    (u3 : η = 0 → IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ * (1 - cplx S))) ∧
      IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (continuation S (s₂ - s₁) (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ) * (1 - cplx S))))
    (h : bErr S 𝒬 η z₁ z₂ G g s₁ s₂ e) : bOk S 𝒬 η z₁ z₂ G g s₁ s₂ e :=
  ⟨u1, u2, h.1, h.2.1, fun h0 => ⟨(u3 h0).1, (u3 h0).2, h.2.2 h0⟩⟩

/-- The semicircle value at the lower parameter is the conjugate. -/
lemma mscLowF_eq' {z : ℂ} {η : ℝ} (hη : 0 ≤ η) (hz : z.im = η) : mscLowF z = conj (mscF z) := by
  have e : (⟨z.re, η⟩ : ℂ) = z := Complex.ext rfl hz.symm
  have := mscLowF_eq (E := z.re) hη
  rwa [e] at this

/-- **Part (b) for all doubling intervals, times and pairs of parameters.** -/
theorem partB_union (hpath : QD.M1Path.Stmt) (hboxes : QD.M2Boxes.Stmt) (hcont : QD.M2Continuation.Stmt)
    (hito : QD.M2Ito.Stmt) (hmax : QD.M2Maximal.Stmt) (hcoef : QD.ContinuationCoefficients.Stmt)
    (hloc : QD.ContinuationLocal.Stmt) (hlocz : QD.M2Localization.Stmt) (hInc : QD.Increments.Stmt)
    (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt) (hdist : QD.M3DistanceboundClaim.Stmt)
    (hF : QD.M7aFourierCutoffClaim.Stmt) (hinv : QD.M7aInversesClaim.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hex : QD.ExitStopping.Stmt) (hward : QD.WardPairClaim.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cgrid : ℝ} (hCg : 0 < Cgrid) {qStar : ℕ}
    (hq : (10 : ℝ) ^ (14 : ℕ) < qStar) {Cd : ℝ} (hCd : 100 ≤ Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) {ν₀ : ℝ} (hν0 : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) :
    ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∃ K c' J₀ : ℝ, 0 < K ∧ 0 < c' ∧ ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M → ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J → ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Icc a b) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    (∀ ω, IsRangeOne (H' sJ ω)) →
    ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ),
    IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) → (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) → ∀ B : Set Ω,
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z (gP z t ω) ∧
      M4.BasicBounds n J (J ^ ν₀) (heightLength (1 - (t : ℝ)) η)
        (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) ∧ M4.OffDiagonalBound (J ^ ν₀) (H' t ω) ∧
      M4.EvolutionCore (walkMatrix c Λ) t η (mscF z) n (J ^ ν₀) ε₂
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (gP z t ω) ∧
      M4.ContinuationTests 1 (walkMatrix c Λ) (gP z sJ ω) (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) n J η t sJ sF qStar Cd further ∧
      (∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z₂) (mscF z) (mscLowF z₂) (gP z t ω)
            (fun x => conj (gP z₂ t ω x))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        distSame (1 - t) η (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
            (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω)))
          (walkKernel (walkMatrix c Λ) t (mscF z) (mscF z₂)) ≤ ε₂) ∧
      (η = 0 →
        IsUnit (realT (cellAverage 𝒢) t z.re (gP z t ω)) ∧
        IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
          (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t z.re (gP z t ω))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(gP z t ω x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)) →
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ k : ℕ, ∃ sa sb : ℝ≥0, sJ ≤ sa ∧ sb ≤ sF ∧
          heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η ∧
          heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) ∧
          ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ sb ∧ s₂ ≤ σ ω ∧ ∃ z₁ ∈ U, ∃ z₂ ∈ U,
            ¬ bOk (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
              (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
              (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))}) ≤
        ENNReal.ofReal (K * Real.exp (K * J ^ ν₀ - c' * J ^ (0.00005 : ℝ))) * P A := by
  obtain ⟨εU, hεU, hU⟩ := b_units hinv hc0 hc1 ha hab hb
  obtain ⟨εE, hεE, hE⟩ := partB_err_union hpath hboxes hcont hito hmax hcoef hloc hlocz hInc hob hstab hdist hF hinv
    haug hex hward hrc hIF hIE hc0 hc1 ha hab hb hCg hq hCd hfur hν0 hν1
  refine ⟨min εU εE, lt_min hεU hεE, fun ε₂ hε0 hε => ?_⟩
  obtain ⟨K, c', J₀, hK, hc', hP⟩ := hE ε₂ hε0 (hε.trans (min_le_right _ _))
  refine ⟨K, c', J₀, hK, hc', ?_⟩
  intro M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hBI hr₀ σ gP hσ hσr B hB A hA
  refine le_trans (measure_mono ?_) (hP M J hJ n hset Λ hΛ c hc hdeg 𝒢 h𝒢 η U hUc hUre Ω mΩ P ℱ W hW sJ sF hsJ hsF H'
    hBI hr₀ σ gP hσ hσr B hB A hA)
  obtain ⟨-, -, -, hn1, -, -, hη0, hηJ, hηn, hUim, hU0⟩ := setting_facts hset hUc
  have hJ2 : (2 : ℝ) ≤ J := hset.1
  have hη1 : η ≤ 1 := hηJ.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  obtain ⟨hF1, -⟩ := finalTime_le_one hn1 η
  rintro ω ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z₁, hz₁, z₂, hz₂, hbad⟩
  refine ⟨⟨hωA, hωB⟩, k, sa, sb, h1, h2, h3, h4, s₁, s₂, g1, g2, g3, g4, z₁, hz₁, z₂, hz₂, fun herr => hbad ?_⟩
  have hsbF : (sb : ℝ) ≤ M7.finalTime n η := hsF ▸ NNReal.coe_le_coe.2 h2
  have hs₂F : (s₂ : ℝ) ≤ M7.finalTime n η := (NNReal.coe_le_coe.2 g3).trans hsbF
  have hposb : 0 < 1 - (sb : ℝ) + η := pos_of_le_finalTime hn1 hηn hsbF
  have hpos₂ : 0 < 1 - (s₂ : ℝ) + η := pos_of_le_finalTime hn1 hηn hs₂F
  have hh := (heightLength_doubling (NNReal.coe_le_coe.2 (g1.trans g2)) (NNReal.coe_le_coe.2 g3) hposb h4).2
  have hB₁ := hB ω hωB s₁ (h1.trans g1) (g2.trans g4) z₁ hz₁
  have hlow : mscLowF z₂ = conj (mscF z₂) := mscLowF_eq' hη0 (hUim z₂ hz₂)
  have ho := small_of_distFromWalk hε0.le (hUim z₁ hz₁) (hUim z₂ hz₂) ((hB₁.2.2.2.2.2.1 z₂ hz₂).1)
  rw [hlow] at ho
  obtain ⟨u1, u2, u3⟩ := hU ε₂ hε0 (hε.trans (min_le_left _ _)) n Λ hΛ c hc hdeg η z₁ z₂ hη0 hη1 (hUim z₁ hz₁)
    (hUim z₂ hz₂) (hUre z₁ hz₁) (hUre z₂ hz₂) sa s₁ s₂ sa.coe_nonneg (NNReal.coe_le_coe.2 g1) (NNReal.coe_le_coe.2 g2)
    (hs₂F.trans hF1) hpos₂ hh _ _ ho (hB₁.2.2.2.2.2.1 z₂ hz₂).2
  refine bOk_of u1 u2 (fun h0 => ⟨?_, u3 h0 (hU0 h0 z₁ hz₁ z₂ hz₂)⟩) herr
  obtain rfl := hU0 h0 z₁ hz₁ z₂ hz₂
  exact ((hB ω hωB s₂ ((h1.trans g1).trans g2) g4 z₁ hz₁).2.2.2.2.2.2 h0).2.1

end QD.FContinuation
