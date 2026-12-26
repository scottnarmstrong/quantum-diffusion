module

public import QD.Statements.M7.FContinuation
public import QD.Proofs.FContinuation.BErrUnionIn

/-!
# Proposition 11.5, part (b): the shape of the estimates at one interval, mesh point and pair

proof of Proposition 11.5. Steps 1–3 bound, at one doubling interval `[s_a, s_b]`, one deterministic mesh point
`s' ∈ [s_a, s_b]` and one pair `z₁, z₂ ∈ U`, the differences of the continuations to `s'` of the data at `s₁ ≤ s₂ ≤ s' ∧ σ`
(`meshEst`: the three estimates `hsame`, `hopp`, `hreal` of `bErr_of_step2` at `s'`), outside an event of small probability given
`𝔉_{s_J}`. `FeedBound` is that per-point bound, with the error `h_a^{-0.2}/4` and the failure probability
`C exp(C J^{ν₀} - c' J^{0.00005})`; `EventHyp` is the hypothesis on the event `B` of the statement. The union over the intervals,
mesh points and pairs is `partB_err_union_of_feed` (`BErrUnionAll.lean`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The estimates at the mesh point `s'`** for the pair `(z₁, z₂)` and the times `s₁ ≤ s₂ ≤ s'`, read on the resolvents `G`
and the trace fields `g` of one path, with the error `e`: the hypotheses `hsame`, `hopp`, `hreal` of `bErr_of_step2`. -/
def meshEst (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (η : ℝ) (z₁ z₂ : ℂ)
    (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℂ → ℝ≥0 → Λ → ℂ) (s₁ s₂ s' : ℝ≥0) (e : ℝ) : Prop :=
  distSame (1 - (s' : ℝ)) η (continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)))
      (continuation S ((s' : ℝ) - s₁) (twoRes (G z₁ s₁) (G z₂ s₁))) ≤ e ∧
  distOppCirc S 𝒬 (1 - (s' : ℝ)) (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (mscF z₁) (mscLowF z₂))
      (traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x)) (continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ))
      (traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x)) (continuation S ((s' : ℝ) - s₁) (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ)) ≤
    ENNReal.ofReal e ∧
  (η = 0 →
    M7.realDataDiff S 𝒬 (1 - (s' : ℝ)) (vStarPair (mscF z₁) (mscLowF z₂))
      (traceGap (g z₁ s₂) fun x => conj (g z₂ s₂ x)) (continuation S ((s' : ℝ) - s₂) (twoRes (G z₁ s₂) (G z₂ s₂)ᴴ))
      (traceGap (g z₁ s₁) fun x => conj (g z₂ s₁ x)) (continuation S ((s' : ℝ) - s₁) (twoRes (G z₁ s₁) (G z₂ s₁)ᴴ)) ≤
    ENNReal.ofReal e)

/-- The hypothesis of the statement on the event `B`: up to `σ`, the branch, the bounds, the tests (final time `s_fin`), the
distances and, at a real parameter, the transfer conditions, for the trace fields `gP`. -/
def EventHyp {Ω : Type} (c : Cond) (n : ℕ) (J ν₀ ε₂ η : ℝ) (U : List ℂ) (𝒢 : Finpartition Λ) (qStar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) (sJ sF : ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (σ : Ω → ℝ≥0)
    (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ) (B : Set Ω) : Prop :=
  ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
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
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(gP z t ω x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)

/-- **The shape of the per-point bound of Steps 1–3** (proof of Proposition 11.5): in the setting of
`partB_err_union`, for every doubling interval `[s_a, s_b]` (index `k`), deterministic mesh point `s' ∈ [s_a, s_b]` and pair
`z₁, z₂ ∈ U`, the estimates `meshEst` at `s'` with the error `h_a^{-0.2}/4` hold for all `s_a ≤ s₁ ≤ s₂ ≤ s' ∧ σ` outside an
event of probability at most `C exp(C J^{ν₀} - c' J^{0.00005})` given `𝔉_{s_J}`. -/
def FeedBound (cstar a b Cgrid : ℝ) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) : Prop :=
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ → ∃ C c' J₀ : ℝ, 0 < C ∧ 0 < c' ∧ ∀ (M : ℕ) (J : ℝ), J₀ ≤ J →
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
    EventHyp c n J ν₀ ε₂ η U 𝒢 qStar Cd further sJ sF H' σ gP B →
    ∀ (k : ℕ) (sa sb : ℝ≥0), sJ ≤ sa → sb ≤ sF →
    heightLength (1 - (sa : ℝ)) η = 2 ^ k * heightLength (1 - (sJ : ℝ)) η →
    heightLength (1 - (sb : ℝ)) η = min (2 * heightLength (1 - (sa : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) →
    ∀ s' : ℝ≥0, sa ≤ s' → s' ≤ sb → ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ∃ s₁ s₂ : ℝ≥0, sa ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ s' ∧ s₂ ≤ σ ω ∧
          ¬ meshEst (walkMatrix c Λ) (cellAverage 𝒢) η z₁ z₂
            (fun z t => shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) (fun z t => gP z t ω) s₁ s₂ s'
            (heightLength (1 - (sa : ℝ)) η ^ (-0.2 : ℝ) / 4)}) ≤
        ENNReal.ofReal (C * Real.exp (C * J ^ ν₀ - c' * J ^ (0.00005 : ℝ))) * P A

/-- `bErr` is monotone in the error. -/
lemma bErr_mono {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ : ℝ≥0} {e e' : ℝ}
    (h : bErr S 𝒬 η z₁ z₂ G g s₁ s₂ e) (he : e ≤ e') : bErr S 𝒬 η z₁ z₂ G g s₁ s₂ e' :=
  ⟨h.1.trans he, h.2.1.trans (ENNReal.ofReal_le_ofReal he),
    fun h0 => (h.2.2 h0).trans (ENNReal.ofReal_le_ofReal he)⟩

end QD.FContinuation
