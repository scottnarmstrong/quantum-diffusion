module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M2.Ito

/-!
# Lemma 11.4 (Coefficients for a conjugate pair): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.ContinuationCoefficients

/-- **Lemma 11.4**.

Clause map (paper clause; Lean form; difference and reason):

* "Up to `σ`": `σ` (§11.2) is the first contact with the stopping bounds and is not a definition. The lemma is
  deterministic at each time; it is stated at one time `s ∈ [s_J, s_fin]` at which the bounds defining `σ` that the proof uses
  hold (non-strict, as at and before first contact): the off-diagonal bound (8.4) (`M4.OffDiagonalBound R H`, part of
  the exit conditions of §8); the basic bounds `M4.BasicBounds n J R h G₀ G` (`L = J`, `s₀ = s_J`); the conditions of the evolution
  `M4.EvolutionCore` with `ε₂` (which contain (11.8) for the conjugate and repeated pairs); the tests for the
  continuation `M4.ContinuationTests 1` with `s_in = s_J`; the branch at `s` and at `s_J`. The distance conditions of `σ` enter
  only through `EvolutionCore`. The proof (proof of Lemma 11.4) cites only the basic bounds, the tests (Proposition 8.8),
  (11.9), `ϱ ≤ R⁴` and `log(n+M) ≤ R`; the other stopping bounds of `σ` (`‖H‖ ≤ R²`, block change `≤ J^{-1/4}`)
  are not hypotheses, so that both users can supply every hypothesis (Proposition 11.5's stopping bounds contain all of them).
* Setting: as in `QD.Propagation.Stmt` (§11 standing setting); one upper parameter `z` (`Im z = η ≥ 0`, real part in `I`) and its
  conjugate ("for a conjugate pair"); `m = msc(z)` (`mscBoundary` at `η = 0`); `s_fin = M7.finalTime n η`.
* (11.12): `N_ι = pairNoise S s G Gᴴ ι` (the noise of `X⁺_s = 𝒳(G, G^*)`, (11.10)),
  `Υ_X = M7.remainderDrift S s G Gᴴ`, `υ = R² h_d^{1/2} h⁻¹` of Definition 8.4 (`M4.upsilonCont`, `h_d` of the base family):
  `‖∑_ι N_ι^*N_ι‖ + ‖∑_ι N_ιN_ι^*‖ + h²‖Υ_X‖ ≤ C R^{1000} υ h⁶`.
* (11.13): `‖(1 - τX⁺⁺_sS)⁻¹‖_{∞→∞} ≤ C R^{10}` (`traceSolve`); invertibility added.
* Constants: `C` depends on `c_*, I`, the base order and constant and the further families (through Proposition 8.8); `ε₂`
  "sufficiently small" (`∃ ε₂⁰, ∀ ε₂ ≤ ε₂⁰`); "for large `J`" (`J₀`).

Uses: Proposition 11.5 (Step 2-3: the coefficients of (11.10)), Proposition 11.1 (its event carries
(11.13) at every time, which Corollary 12.2 uses).

Not vacuous: the hypotheses hold up to `σ` in Proposition 11.1.

Words of the proof: Proposition 8.8 gives (8.7); (6.13), (8.12); Lemma 5.4 with `ϱ ≤ R⁴`; feedback bound
(11.14) via Lemma 7.2; (11.15); rank-one bound (6.18); Schur's test. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ qStar : ℕ, (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∀ Cd : ℝ, 100 ≤ Cd → ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ C ε₂₀ J₀ : ℝ, 0 < C ∧ 0 < ε₂₀ ∧
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ M : ℕ, ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (η : ℝ) (z : ℂ), 0 ≤ η → z.im = η → z.re ∈ Set.Icc a b → η ≤ J ^ (-10 : ℝ) →
  ∀ s : ℝ, timeOf J ≤ s → s ≤ M7.finalTime n η →
  ∀ (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H.IsHermitian →
    let S := walkMatrix cf Λ
    let R : ℝ := J ^ ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary z.re
    let h : ℝ := heightLength (1 - s) η
    let G₀ := shiftedResolvent H₀ S (timeOf J) z g₀
    let G := shiftedResolvent H S s z g
    let υ : ℝ := M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J h (heightLength (1 - timeOf J) η)) h
    M4.IsStabilityBranch H₀ S (timeOf J) z g₀ → M4.IsStabilityBranch H S s z g →
    M4.OffDiagonalBound R H → M4.BasicBounds n J R h G₀ G → M4.EvolutionCore S s η m n R ε₂ G g →
    M4.ContinuationTests 1 S g₀ G₀ G n J η s (timeOf J) (M7.finalTime n η) qStar Cd further →
      matOpNorm (∑ ι : CubeDirection Λ M, (pairNoise S s G Gᴴ ι)ᴴ * pairNoise S s G Gᴴ ι) +
          matOpNorm (∑ ι : CubeDirection Λ M, pairNoise S s G Gᴴ ι * (pairNoise S s G Gᴴ ι)ᴴ) +
          h ^ 2 * matOpNorm (M7.remainderDrift S s G Gᴴ) ≤ C * R ^ 1000 * υ * h ^ 6 ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
      normInfInf (traceSolve S s G) ≤ C * R ^ 10

end QD.ContinuationCoefficients
