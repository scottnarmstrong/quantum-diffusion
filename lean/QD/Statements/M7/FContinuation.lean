module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments

/-!
# Proposition 11.5 (One doubling along the continuation): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.FContinuation

/-- **Proposition 11.5** (proof §11.3).

Clause map (paper clause; Lean form; difference and reason):

* Setting of §11 as in `QD.Propagation.Stmt`: cube, field with (C3), `M6.IsInitialSetup ν₀ J n M`, parameters `U` at
  `η = 0` (one real `E`) or `η > 0` (`M6.IsInitialParams`, which contains "`|Δ| ≤ J^{0.005}η` at every pair"), real parts in `I`,
  a Brownian family and the input path on `[s_J, s_fin]`; `s_in = s_J`. The input at `s_J` has range one (`IsRangeOne`, "a
  Hermitian input supported on the sites and nearest-neighbor bonds"), as in `QD.Longprofile.Stmt`; Lemma 11.3 needs it. "Let the cells have diameter at most `CJ`": a grid with
  `M3.gridDiameter 𝒢 ≤ C_grid J`. "In the tests for the continuation, let `q_* > 10^{14}`"; `C_d ≥ 100`, further families with
  `q ≥ q_*`, `C_fam ≥ C_d`.
* "let `σ ≤ s_ex` be a common stop up to which the distances ... are at most `ε₂`": `σ` is a stopping time (Mathlib's
  `IsStoppingTime`) with values in `[s_J, s_fin]`; the branch processes `gP z` solve the trace equation on the branch of
  Proposition 5.1 up to `σ`; `σ ≤ s_ex` (Definition 8.10, built from `ok t` = basic bounds, conditions of the evolution with
  `ε₂`, tests for the continuation) is written as: these conditions hold at every `t ∈ [s_J, σ]` (non-strict, as up to the first
  contact; `QD.M4.exitTime` is the first strict violation, so the two readings agree for continuous paths), for `ω` in an
  arbitrary set `B` ("on the event of Proposition 11.5", proof of Proposition 11.1; off the initial event the input is arbitrary and the bounds may
  fail already at `s_J`); the conclusion is for `A ∩ B` (outer measure, so `B` need not be measurable; the
  proof stops the integrands at the first failure). The exit condition (8.10) (`M4.MomentHyp`) is not among the hypotheses:
  the statement is more general, and stays true because the proof (proof of Proposition 11.5, §11.3) does not cite (8.10): it takes (8.7) from
  Proposition 8.8, which needs only the basic bounds and the tests; the distances of
  each pair (`distFromWalk`, opposite signs) and of each equal-sign pair (`distSame`), and at `η = 0` the relative error and the
  cell root mean square of `Im g - Im msc`, are at most `ε₂` on `[s_J, σ]`. `ε₂` is "the" small structural constant:
  `∃ ε₂⁰, ∀ ε₂ ≤ ε₂⁰`. The off-diagonal bound (8.4) is included in the exit conditions (§8, Definition 8.6).
* "For large `J`, outside an event of probability at most `exp(-J^{0.00004})` given `𝔉_{s_in}`": `∃ J₀, ∀ J ≥ J₀`, and for
  `A ∈ ℱ_{s_J}`, `P(A ∩ ¬Good) ≤ exp(-J^{0.00004}) P(A)`.
* "for every doubling interval `[s_a, s_b]`": `h(s_a) = 2^k h(s_J)` and `h(s_b) = min(2h(s_a), h(s_fin))` (`k ∈ ℕ`,
  Definition 8.4); "and `s_a ≤ s₁ ≤ s₂ ≤ s_b ∧ σ`".
* (a) `‖(G_{s₂} - G_{s₁})_{xy}‖ ≤ J^{0.00003} h_a^{-1/2}` for every `z ∈ U` and all sites.
* (b) the continuation error from `s₁` at `s₂`: `M7.contErrorOpp` (opposite signs, `η > 0`), `M7.contErrorSame` (equal signs),
  at `η = 0` the distance `M7.contErrorOpp` at `Δ = 0` and `M7.realDataDiff` (`‖[𝒞_{τ₂}]‖_{τ₂} + ‖[T]‖ + ‖[𝓕_{τ₂}]‖`), each
  `≤ h_a^{-0.2}`. Added: the continuation inverses exist; at `η = 0` both transfers are defined.
* (c) "`Δᵢ ≤ h_a^{-0.2}` for `i = 1, 2, 3`, with `Δᵢ` of (7.47) on `[s_a, s_b ∧ σ]`": the solutions are given before the
  event, as a family `Y k z i` (doubling interval `k`, which fixes `s_a, s_b`; `z ∈ U`; `i = 1, 2, 3`) with the hypothesis
  `M3.IsDampedMoment` (started at `s_a`, stopped at `s_b ∧ σ`, for the conjugate pair `X⁺ = 𝒳(G, G^*)` of `z`), and `Good`
  bounds `M3.dampedSup (Y k z i) s_a (s_b ∧ σ) ≤ h_a^{-0.2}`. Quantifying `∀ Y` inside the `ω`-event would let a solution be
  changed on a null set at each `ω` and make the statement false; with `∀ Y` outside, as in
  `QD.M3Moment.Stmt`, the claim is the paper's for each version of "the solution".

Uses: Proposition 11.1 (summation over doubling intervals), Proposition 11.6 (a).

Not vacuous: `σ ≡ s_J`, `B = ∅` or `A = ∅`.

Words of the proof: (11.8); Proposition 8.8; Proposition 7.1 with `w = J^{0.00005}` ((11.16));
Lemma 11.3, Lemma 11.4; boxes of roots Lemma 6.8; Lemma 6.6; Proposition 6.10;
scalar Gaussian maximal inequality; Poincaré on the cube; `M7aFourierCutoffClaim`; `M7aInversesClaim`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ qStar : ℕ, (10 : ℝ) ^ (14 : ℕ) < qStar →
  ∀ Cd : ℝ, 100 ≤ Cd → ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∃ J₀ : ℝ, ∀ M : ℕ, ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Set.Icc a b) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
  ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF →
    (∀ ω, IsRangeOne (H' sJ ω)) →
  ∀ (σ : Ω → ℝ≥0) (gP : ℂ → ℝ≥0 → Ω → Λ → ℂ),
    IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)) → (∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let R : ℝ := J ^ ν₀
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let GP : ℂ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z t ω => shiftedResolvent (H' t ω) S t z (gP z t ω)
    -- the conditions of Definition 8.10 and the distance bounds, up to `σ`, on the event `B`
    ∀ B : Set Ω,
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      M4.IsStabilityBranch (H' t ω) S t z (gP z t ω) ∧
      M4.BasicBounds n J R (hgt t) (GP z sJ ω) (GP z t ω) ∧ M4.OffDiagonalBound R (H' t ω) ∧
      M4.EvolutionCore S t η (msc z) n R ε₂ (GP z t ω) (gP z t ω) ∧
      M4.ContinuationTests 1 S (gP z sJ ω) (GP z sJ ω) (GP z t ω) n J η t sJ sF qStar Cd further ∧
      (∀ z₂ ∈ U,
        distFromWalk S 𝒬 t z (conj z₂) (msc z) (mscLow z₂) (gP z t ω) (fun x => conj (gP z₂ t ω x))
            (twoRes (GP z t ω) (GP z₂ t ω)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        distSame (1 - t) η (twoRes (GP z t ω) (GP z₂ t ω)) (walkKernel S t (msc z) (msc z₂)) ≤ ε₂) ∧
      (η = 0 →
        IsUnit (realT 𝒬 t z.re (gP z t ω)) ∧
        IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (GP z t ω) (GP z t ω)ᴴ * (1 - cplx S))) ∧
        relError S (1 - t) (realT 𝒬 t z.re (gP z t ω)) (twoRes (GP z t ω) (GP z t ω)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts,
          √(boxMean Q (fun x => ‖(gP z t ω x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)) →
    -- the solutions of (7.47) on the doubling intervals, given before the event
    ∀ Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
    (∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → hgt sa = 2 ^ k * hgt sJ → hgt sb = min (2 * hgt sa) (hgt sF) →
      ∀ z ∈ U, ∀ i : Fin 3,
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) S η i sa (fun ω' => min sb (σ ω'))
          (GP z) (fun t ω' => (GP z t ω')ᴴ) (Y k z i)) →
    let Good : Ω → Prop := fun ω =>
      ∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → hgt sa = 2 ^ k * hgt sJ → hgt sb = min (2 * hgt sa) (hgt sF) →
      ∀ s₁ s₂ : ℝ≥0, sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sb → s₂ ≤ σ ω →
        -- (a)
        (∀ z ∈ U, ∀ x y : Λ,
          matOpNorm (block (GP z s₂ ω - GP z s₁ ω) x y) ≤ J ^ (0.00003 : ℝ) * hgt sa ^ (-(1 / 2 : ℝ))) ∧
        -- (b)
        (∀ z₁ ∈ U, ∀ z₂ ∈ U,
          let Xo := fun t : ℝ≥0 => twoRes (GP z₁ t ω) (GP z₂ t ω)ᴴ
          let Xs := fun t : ℝ≥0 => twoRes (GP z₁ t ω) (GP z₂ t ω)
          let v := fun t : ℝ≥0 => traceGap (gP z₁ t ω) fun x => conj (gP z₂ t ω x)
          IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xo s₁ * cplx S)) ∧ IsUnit (1 - ((s₂ - s₁ : ℝ) : ℂ) • (Xs s₁ * cplx S)) ∧
          M7.contErrorSame S s₂ s₁ η (Xs s₂) (Xs s₁) ≤ hgt sa ^ (-0.2 : ℝ) ∧
          M7.contErrorOpp S 𝒬 s₂ s₁ (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (msc z₁) (mscLow z₂))
              (v s₂) (Xo s₂) (v s₁) (Xo s₁) ≤ ENNReal.ofReal (hgt sa ^ (-0.2 : ℝ)) ∧
          (η = 0 →
            IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (Xo s₂ * (1 - cplx S))) ∧
            IsUnit (1 + ((1 - s₂ : ℝ) : ℂ) • (continuation S (s₂ - s₁) (Xo s₁) * (1 - cplx S))) ∧
            M7.realDataDiff S 𝒬 (1 - s₂) (vStarPair (msc z₁) (mscLow z₂)) (v s₂) (Xo s₂) (v s₁)
                (continuation S (s₂ - s₁) (Xo s₁)) ≤ ENNReal.ofReal (hgt sa ^ (-0.2 : ℝ)))) ∧
        -- (c)
        (∀ z ∈ U, ∀ i : Fin 3,
          M3.dampedSup (Y k z i) sa (fun ω' => min sb (σ ω')) ω ≤ ENNReal.ofReal (hgt sa ^ (-0.2 : ℝ)))
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ B ∩ {ω | ¬ Good ω}) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00004 : ℝ)))) * P A

end QD.FContinuation
