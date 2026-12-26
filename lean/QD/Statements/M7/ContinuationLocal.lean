module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M7.ContinuationIto
public import QD.Defs.M3.Band

/-!
# Lemma 11.3 (Localization on a doubling interval): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.ContinuationLocal

/-- **Lemma 11.3** (setting §11.2; proof Lemma 11.3).

"Up to `σ`, each noise coefficient and each contribution of one root to the drift of `C°_{τ'}` and `𝒞_{τ'}` has zero row and
column sums. For these coefficients and those of the last two terms of (11.10), let `n' = h₀^{1+10^{-6}}`,
`n'' = h₀^7`. If either index is farther from the root than `n'/100`, the entry is at most `h₀^{-10^5}` in modulus. Beyond `n''/100`
it is at most `(n+M)^{-N}` for every fixed `N`, for `J` large enough depending on `N`."

Clause map (paper clause; Lean form; difference and reason):

* Setting of §11 as in `QD.ContinuationCoefficients.Stmt`: `0 < c_* ≤ 1/12`, `I = [a, b] ⊂ (-2, 2)`, a grid with cells of diameter
  `≤ C_grid J` (averaging matrix `𝒬`), the tests for the continuation with `q_*`, `C_d ≥ 100` and the further families,
  `0 < ν₀ ≤ 10^{-16}`, `M6.IsInitialSetup ν₀ J n M`, the cube `Λ` (`[Nonempty Λ]`), `S = walkMatrix c Λ`, `R = J^{ν₀}`,
  `s_J = timeOf J`, `s_fin = M7.finalTime n η`. "The small distance threshold" `ε₂`: `∃ ε₂⁰, ∀ ε₂ ≤ ε₂⁰`.
* The pair (§11.1, §11.2): two upper parameters `z₁, z₂` with common imaginary part `0 ≤ η ≤ J^{-10}` and real parts in `I`
  (at `η = 0` one real parameter, `z₁ = z₂ = E`); the opposite-sign pair `(z₁, z̄₂)`: `G₁ = G_s(z₁)`, `G₂ = G_s(z₂)^*` (the
  resolvent at the lower parameter), `Δ = specGap z₁ z̄₂` (`= 0` at a real parameter), `v_* = vStarPair (msc z₁) (msc z̄₂)`.
* "Fix a doubling interval beginning at length `h₀`. For a deterministic final time `s'` in it, consider (11.1) as a
  function of `s ≤ s'`": the doubling interval `[s_a, s_b]` (`h(s_a) = 2^k h(s_J)`, `h(s_b) = min(2h(s_a), h(s_fin))`,
  Definition 8.4), `h₀ = h(s_a)`, and times `s_a ≤ s ≤ s' ≤ s_b`; `τ' = 1 - s'`.
* "Up to `σ`" (`σ` is the common stop of §11.2, not a definition): per-time reading as in
  `QD.ContinuationCoefficients.Stmt`: at the time `s`, for an input `H` (Hermitian) and the input `H₀` at `s_J`, both of range one
  (`IsRangeOne`; §11, "a Hermitian input supported on the sites and nearest-neighbor bonds", plus the increments of `H^Λ`,
  whose directions have range one, so `H = H^Λ_s` has range one too; the exponential conjugation of the proof needs it), with branch
  solutions at `s` and `s_J` for both parameters (`M4.IsStabilityBranch`), the stopping bounds of `σ` that the proof uses hold:
  for each parameter `M4.OffDiagonalBound R H`, `M4.BasicBounds`, `M4.EvolutionCore` with `ε₂`, `M4.ContinuationTests 1`; the
  distances of the pair (`distFromWalk` of `(z₁, z̄₂)`, `distSame` of `(z₁, z₂)`) `≤ ε₂`; at a real parameter also `T` and
  `1 + τX⁺(1 - S)` invertible and the relative error and the cell root mean square `≤ ε₂` (as in `QD.FContinuation.Stmt`).
* The coefficients (`QD/Defs/M7/ContinuationIto.lean`): the noise of `C°_{τ'}` in the direction `ι`,
  `M7.centredCircNoise S 𝒬 Δ v_* s s' G₁ G₂ ι`, the contribution of the root `b` to its drift, `M7.centredCircRootDrift … b`; at a
  real parameter those of `𝒞_{τ'}`, `M7.comparisonNoise`, `M7.comparisonRootDrift` (`Δ = 0`); "the last two terms of
  (11.10)": `N_ι = pairNoise S s G₁ G₂ ι` and the root contributions `Ψ_b = pairRootDrift S s G₁ G₂ b` to `Υ_X`
  (`M7.remainderDrift` is their sum) of the pair `X = 𝒳(G₁, G₂)`.
* Added (Step 2 proves them and the coefficients are defined through them): `1 - (s' - s)XS` and `1 - (s' - s)SX`
  invertible, `1 - τX⁺⁺S` invertible at both parameters (`traceSolve`), `|Δ| + τ' > 0`, and at a real parameter
  `1 + τ'𝒴(1 - S)` invertible (`𝒴` the continuation of `X` to `s'`).
* "zero row and column sums": `∑_y K_{xy} = 0` for every `x` and `∑_x K_{xy} = 0` for every `y`, for each noise coefficient and
  each root contribution of `C°_{τ'}` and (at a real parameter) of `𝒞_{τ'}`.
* "farther from the root": the `ℓ^∞` distance (`supDist`) from the site to which the root is assigned (`Root.site`; a bond goes to
  one endpoint, "fixed in advance"); the root of a direction `ι` is `ι.root`. "If either index is farther ... than `n'/100`, the
  entry is at most `h₀^{-10^5}`; beyond `n''/100` at most `(n+M)^{-N}`": `n' = M7.radiusNear h₀`, `n'' = M7.radiusFar h₀`, for
  the coefficients of `C°_{τ'}`, `𝒞_{τ'}`, `N_ι` and `Ψ_b`. "for every fixed `N`, for `J` large enough depending on `N`":
  `∀ N, ∃ J₀` (the first estimate holds for the same `J₀`).

Uses: Proposition 11.5 (Step 3: localization of the increments, Proposition 6.10).

Not vacuous: the hypotheses hold up to `σ` in Proposition 11.1.

Words of the proof: Step 1 the root variation `τS - uS_r`, `(s' - s)S - uS_r`; (5.22), Lemma 5.8,
(5.34); `∑_{ι∈𝒜}V_ιGV_ι = diag(S_r g)`; the trace coefficient `ġ_ι = -𝓘⟨GV_ιG⟩`; Step 2 bounds on the inverses,
`|Δ + τ'v_*| ≥ c(|Δ| + τ')` (`M7aInversesClaim`); Steps 3-4 approximation by the orbital tests and by exponential decay
(`M7aExpConjClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ qStar : ℕ, (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∀ Cd : ℝ, 100 ≤ Cd → ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ N : ℕ, ∃ J₀ : ℝ, ∀ M : ℕ, ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → z₁.im = η → z₂.im = η → z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    η ≤ J ^ (-10 : ℝ) → (η = 0 → z₁ = z₂) →
    let S := walkMatrix cf Λ
    let 𝒬 := cellAverage 𝒢
    let R : ℝ := J ^ ν₀
    let sJ := timeOf J
    let sF := M7.finalTime n η
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
  -- the doubling interval `[s_a, s_b]`, the time `s` and the horizon `s'`
  ∀ (k : ℕ) (sa sb s s' : ℝ), sJ ≤ sa → sb ≤ sF → hgt sa = 2 ^ k * hgt sJ → hgt sb = min (2 * hgt sa) (hgt sF) →
    sa ≤ s → s ≤ s' → s' ≤ sb →
  ∀ (H₀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀₁ g₀₂ g₁ g₂ : Λ → ℂ), H₀.IsHermitian → H.IsHermitian →
    IsRangeOne H₀ → IsRangeOne H →
    let G₀ : ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z g => shiftedResolvent H₀ S sJ z g
    let Gs : ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z g => shiftedResolvent H S s z g
    -- the stopping bounds of `σ` at the time `s`, for each parameter
    let Stop : ℂ → (Λ → ℂ) → (Λ → ℂ) → Prop := fun z g₀ g =>
      M4.IsStabilityBranch H₀ S sJ z g₀ ∧ M4.IsStabilityBranch H S s z g ∧
      M4.OffDiagonalBound R H ∧ M4.BasicBounds n J R (hgt s) (G₀ z g₀) (Gs z g) ∧
      M4.EvolutionCore S s η (msc z) n R ε₂ (Gs z g) g ∧
      M4.ContinuationTests 1 S g₀ (G₀ z g₀) (Gs z g) n J η s sJ sF qStar Cd further
    Stop z₁ g₀₁ g₁ → Stop z₂ g₀₂ g₂ →
    -- the distances of the pair
    distFromWalk S 𝒬 s z₁ (conj z₂) (msc z₁) (mscLow z₂) g₁ (fun x => conj (g₂ x)) (twoRes (Gs z₁ g₁) (Gs z₂ g₂)ᴴ) ≤
      ENNReal.ofReal ε₂ →
    distSame (1 - s) η (twoRes (Gs z₁ g₁) (Gs z₂ g₂)) (walkKernel S s (msc z₁) (msc z₂)) ≤ ε₂ →
    -- at a real parameter
    (η = 0 →
      IsUnit (realT 𝒬 s z₁.re g₁) ∧
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (Gs z₁ g₁) (Gs z₁ g₁)ᴴ * (1 - cplx S))) ∧
      relError S (1 - s) (realT 𝒬 s z₁.re g₁) (twoRes (Gs z₁ g₁) (Gs z₁ g₁)ᴴ) ≤ ENNReal.ofReal ε₂ ∧
      ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(g₁ x).im - (mscBoundary z₁.re).im‖ ^ 2)) ≤ ε₂) →
    let G₁ := Gs z₁ g₁
    let G₂ := (Gs z₂ g₂)ᴴ
    let X := twoRes G₁ G₂
    let Δ := specGap z₁ (conj z₂)
    let vs := vStarPair (msc z₁) (mscLow z₂)
    let h₀ := hgt sa
    let ZeroSums : Matrix Λ Λ ℂ → Prop := fun K => (∀ x, ∑ y, K x y = 0) ∧ ∀ y, ∑ x, K x y = 0
    let Local : Root Λ → Matrix Λ Λ ℂ → Prop := fun r K => ∀ x y : Λ,
      ((M7.radiusNear h₀ / 100 < (supDist x.1 (Root.site r).1 : ℝ) ∨
          M7.radiusNear h₀ / 100 < (supDist y.1 (Root.site r).1 : ℝ)) →
        ‖K x y‖ ≤ h₀ ^ (-(10 : ℝ) ^ (5 : ℕ))) ∧
      ((M7.radiusFar h₀ / 100 < (supDist x.1 (Root.site r).1 : ℝ) ∨
          M7.radiusFar h₀ / 100 < (supDist y.1 (Root.site r).1 : ℝ)) →
        ‖K x y‖ ≤ ((n : ℝ) + M) ^ (-(N : ℝ)))
    -- the inverses defining the coefficients
    (IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) ∧ IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X)) ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z₁ g₁) (Gs z₁ g₁) * cplx S)) ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gs z₂ g₂) (Gs z₂ g₂) * cplx S)) ∧
      0 < ‖Δ‖ + (1 - s') ∧
      (η = 0 → IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) X * (1 - cplx S))))) ∧
    -- zero row and column sums
    (∀ ι : CubeDirection Λ M, ZeroSums (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι)) ∧
    (∀ r : Root Λ, ZeroSums (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r)) ∧
    (η = 0 →
      (∀ ι : CubeDirection Λ M, ZeroSums (M7.comparisonNoise S 𝒬 0 vs s s' G₁ G₂ ι)) ∧
      ∀ r : Root Λ, ZeroSums (M7.comparisonRootDrift S 𝒬 0 vs s s' G₁ G₂ r)) ∧
    -- localization
    (∀ ι : CubeDirection Λ M,
      Local ι.root (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι) ∧ Local ι.root (pairNoise S s G₁ G₂ ι) ∧
      (η = 0 → Local ι.root (M7.comparisonNoise S 𝒬 0 vs s s' G₁ G₂ ι))) ∧
    ∀ r : Root Λ,
      Local r (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) ∧ Local r (pairRootDrift S s G₁ G₂ r) ∧
      (η = 0 → Local r (M7.comparisonRootDrift S 𝒬 0 vs s s' G₁ G₂ r))

end QD.ContinuationLocal
