module

public import QD.Statements.M7.FContinuation
public import QD.Statements.M1.M1Path
public import QD.Statements.M2.M2Boxes
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M7.ContinuationCoefficients
public import QD.Statements.M7.ContinuationLocal
public import QD.Statements.M2.M2Localization
public import QD.Statements.M3.Increments
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M1.Stability
public import QD.Statements.M3.M3DistanceboundClaim
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Statements.M7.M7aInversesClaim
public import QD.Statements.Exist.AugmentBrownian
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M1.WardPairClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.FContinuation.BErrUnionWard
public import QD.Proofs.FContinuation.BErrUnionMesh
public import QD.Proofs.FContinuation.BErrUnionAll
public import QD.Proofs.FContinuation.BFeedBound

/-!
# Proposition 11.5, part (b): the error bounds, union over the doubling intervals, mesh points and pairs

proof of Proposition 11.5. Statement `partB_err_union` (moved from `BErr.lean`, which `BMesh.lean` imports); its plan
and status are in `BErr.lean`'s docstring. It is `partB_err_union_of_feed` (`BErrUnionAll.lean`, the union over intervals, mesh
points and pairs) applied to the per-point bound `FeedBound` (`BErrUnionShape.lean`) of Steps 1–3, proved as `feedBound`
(`BFeedBound.lean`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

/-- **The error bounds of part (b) for all doubling intervals, times and pairs of parameters.** -/
theorem partB_err_union (_hpath : QD.M1Path.Stmt) (hboxes : QD.M2Boxes.Stmt) (hcont : QD.M2Continuation.Stmt)
    (hito : QD.M2Ito.Stmt) (hmax : QD.M2Maximal.Stmt) (_hcoef : QD.ContinuationCoefficients.Stmt)
    (hloc : QD.ContinuationLocal.Stmt) (hlocz : QD.M2Localization.Stmt) (hInc : QD.Increments.Stmt)
    (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt) (_hdist : QD.M3DistanceboundClaim.Stmt)
    (_hF : QD.M7aFourierCutoffClaim.Stmt) (hinv : QD.M7aInversesClaim.Stmt) (haug : QD.AugmentBrownian.Stmt)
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
            ¬ bErr (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
              (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂
              (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ))}) ≤
        ENNReal.ofReal (K * Real.exp (K * J ^ ν₀ - c' * J ^ (0.00005 : ℝ))) * P A :=
  partB_err_union_of_feed hInc hob hstab hinv hboxes haug hex hward hrc hc0 hc1 ha hab hb hq hCd hfur
    (feedBound hInc hob hstab hIF hito hcont hIE hmax hex haug hrc hlocz hloc hinv hboxes hc0 hc1 ha hab hb hCg hq hCd hfur
      hν0 hν1)

end QD.FContinuation
