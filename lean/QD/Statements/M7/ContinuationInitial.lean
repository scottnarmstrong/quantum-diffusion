module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band

/-!
# Lemma 11.2 (Initial values of the orbital tests): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.ContinuationInitial

/-- **Lemma 11.2**.

Clause map (paper clause; Lean form; difference and reason):

* Setting and constants as in `QD.Propagation.Stmt` (§11 setting; order of §11.1): `C_emp`, then `C_w`
  ("Taking `C_w` large"; `C_w` is chosen after `C_emp` and before `q_*`), `q_*`, `C_d`, `q₀`, `μ₀`, further families, `ν₀`.
  The grid `𝒢` has cells of diameter at most `C_grid J`.
* "Under items (i) and (iii) of Definition 10.2 with `μ ≤ μ₀`": for the input `H_in` at `s_J` (Hermitian, range one) and every
  choice
  of the upper solutions `g_z` (`η > 0`), resp. the positive branch `g` (`η = 0`), the items (i) (crude bounds
  `CrudeBoundsCore C_pr q₀ J R`) and (iii) (distances `≤ μ`; at `η = 0` the distance for equal signs, the relative error with
  its inverse, the cell root mean squares; displacement errors `≤ 1/4`), written out as in `M6.InitialEstimateUpper/Real` without
  item (ii). Quantifying over the solutions rather than asserting their existence is equivalent by uniqueness (Proposition 5.1) and
  keeps the conclusions attached to them.
* "the left sides in (8.2) at `s_J` are `o(1)` times their right sides as `J → ∞`": `∀ θ > 0, ∃ J₁, ∀ J ≥ J₁`, the tests for
  the continuation (`M4.ContinuationTests θ`, both orientations, base and further families) at `s = s_in = s_J` with
  `G = G₀ = G_{s_J}`, for every `z ∈ U`.
* "Item (ii) implies (P1)": for every `η` (upper parameters and the real energy `E`), adding item (ii) (`M3.ExcessesAtMost
  C_emp μ Q` on boxes of sides `≥ J`) gives `M4.PersistP1 η J C_d C_w n S g_z` (`η ≤ J^{-10}`, empirical bounds with some
  `c_w ≤ C_d^{-4}`). At `η = 0` this is `M4.PersistP1 0 …` for the positive branch, which the M4 statements take as a hypothesis
  for every `η` (proof of Proposition 11.1 applies Proposition 8.11 to each upper parameter, `E + i0` included).
* "The two norms in (11.7) stay below `R²/2` outside an event of conditional probability at most `Cn³exp(-cMJ²R⁴)`": for the
  Brownian path from `s_J` to `s_fin` with input `H'_{s_J}`, `A ∈ ℱ_{s_J}`:
  `P(A ∩ {Init ∧ ∃ s ∈ [s_J, s_fin], ‖H'_s‖ ≥ R²/2 ∨ ‖H'_s - ∑PₓH'_sPₓ‖ ≥ R²/2}) ≤ Cn³exp(-cMJ²R⁴) P(A)`, with `Init` the crude
  bounds (item (i)) of the input at one upper parameter (the proof uses only "the initial norms ... at most `R` and `2R`").

Uses: Proposition 11.1 (initial values for Proposition 8.11, (P1), the path norms of the common stop).

Not vacuous: the hypotheses hold for the path from zero on the event of Proposition 10.3.

Words of the proof: profile sums over shells; smooth cutoff and `M7aFourierCutoffClaim`; `M7aExpConjClaim`; Ward identity; rank
factor `M4RankClaim`; Jensen for `S`; `M7aBlockNetsClaim` with `a = R²/20` and Schur's test. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ Cw : ℝ, 1 ≤ Cw ∧
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∃ Cfam₀ : ℕ → ℝ,
  ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ θ : ℝ, 0 < θ →
  ∃ J₀ : ℝ, ∀ M : ℕ, ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Set.Icc a b) →
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
  ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
    let S := walkMatrix cf Λ
    let 𝒬 := cellAverage 𝒢
    let R : ℝ := J ^ ν₀
    let Gof : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun H z g => shiftedResolvent H S sJ z g
    -- items (i) and (iii) of Definition 10.2 at upper parameters, for the solutions `gU`
    let ItemsUpper : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop := fun H gU =>
      (∀ z ∈ U, CrudeBoundsCore Cpr q₀ J R H (Gof H z (gU z))) ∧
      (∀ z₁ ∈ U, ∀ z₂ ∈ U,
        distFromWalk S 𝒬 sJ z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gU z₁) (fun x => conj (gU z₂ x))
            (twoRes (Gof H z₁ (gU z₁)) (Gof H z₂ (gU z₂))ᴴ) ≤ ENNReal.ofReal μ ∧
        distSame (tauOf J) z₁.im (twoRes (Gof H z₁ (gU z₁)) (Gof H z₂ (gU z₂)))
            (walkKernel S sJ (scStieltjes z₁) (scStieltjes z₂)) ≤ μ) ∧
      ∀ z ∈ U, ∀ i, displacementError (tauOf J) z.im i (twoRes (Gof H z (gU z)) (Gof H z (gU z))ᴴ)
          (walkKernel S sJ (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 4
    -- items (i) and (iii) of Definition 10.2 at a real parameter, for the positive branch `g`
    let ItemsReal : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ → (Λ → ℂ) → Prop := fun H E g =>
      CrudeBoundsCore Cpr q₀ J R H (Gof H E g) ∧
      distSame (tauOf J) 0 (twoRes (Gof H E g) (Gof H E g)) (walkKernel S sJ (mscBoundary E) (mscBoundary E)) ≤ μ ∧
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes (Gof H E g) (Gof H E g)ᴴ * (1 - cplx S))) ∧
      relError S (tauOf J) (realT 𝒬 sJ E g) (twoRes (Gof H E g) (Gof H E g)ᴴ) ≤ ENNReal.ofReal μ ∧
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) ∧
      ∀ i, displacementError (tauOf J) 0 i (twoRes (Gof H E g) (Gof H E g)ᴴ)
          (walkKernel S sJ (mscBoundary E) (conj (mscBoundary E))) ≤ 1 / 4
    let Tests : (ℂ → Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun gU H =>
      ∀ z ∈ U, M4.ContinuationTests θ S (gU z) (Gof H z (gU z)) (Gof H z (gU z)) n J η sJ sJ sF qStar Cd further
    -- the tests at `s_J`
    (∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian → IsRangeOne H →
      (0 < η → ∀ gU : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H S sJ z (gU z)) → ItemsUpper H gU →
        Tests gU H ∧
        -- item (ii) implies (P1)
        ((∀ z ∈ U, ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q (Gof H z (gU z)) (gU z)) →
          ∀ z ∈ U, M4.PersistP1 η J Cd Cw n S (gU z))) ∧
      (η = 0 → ∀ E : ℝ, U = [(E : ℂ)] → ∀ g : Λ → ℂ, IsPositiveBranch H S sJ E g → ItemsReal H E g →
        Tests (fun _ => g) H ∧
        -- item (ii) implies (P1), at `η = 0`
        ((∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q (Gof H E g) g) →
          M4.PersistP1 0 J Cd Cw n S g))) ∧
    -- the path norms
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsBrownianInterval ℱ S W H' sJ sF →
    ∀ z ∈ U, ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ {ω | (∃ g : Λ → ℂ, M4.IsStabilityBranch (H' sJ ω) S sJ z g ∧
            CrudeBoundsCore Cpr q₀ J R (H' sJ ω) (Gof (H' sJ ω) z g)) ∧
          ∃ s : ℝ≥0, sJ ≤ s ∧ s ≤ sF ∧
            (R ^ 2 / 2 ≤ matOpNorm (H' s ω) ∨
              R ^ 2 / 2 ≤ matOpNorm (H' s ω - ∑ x, siteProj M x * H' s ω * siteProj M x))}) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c * M * J ^ 2 * R ^ 4))) * P A

end QD.ContinuationInitial
