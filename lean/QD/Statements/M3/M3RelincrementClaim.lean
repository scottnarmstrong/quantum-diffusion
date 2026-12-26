module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto
public import QD.Defs.Setting.Inputs

/-!
# Claim `M3RelincrementClaim`: the exact statement

Source: §7.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3RelincrementClaim

/-- **Claim `M3RelincrementClaim`**, §7.1 ("By the cancellation for each root in Lemma 6.3, the
increment `Y` of a centered matrix for a group of roots has `Y𝟙 = Yᵗ𝟙 = 0`. The inverse hypotheses of that cancellation hold by
(7.7) and Step 1 of the proof of Proposition 7.1").

Setting and hypotheses: those of `QD.Increments.Stmt` (the stopped interval up to `σ ∧ s'`, the data, fourth-power and distance
hypotheses at both parameters), written out; constants `L₀`, `ε₂₀` (the hypotheses of Step 1 need `ε₂` small and `L` large).

Clause map: "the increment `Y` of a centered matrix for a group of roots has `Y𝟙 = Yᵗ𝟙 = 0`": for every group `𝒮` and every increment
process `I` of `C°_{τ'}` (opposite signs) and of `𝒞_{τ'}` (`= 𝒞_{τ'} - α_{τ'}diag(Tᵗ𝟙)` at a real conjugate pair, `Δ = 0`) over `𝒮`
(`QD.M3.IsGroupIncrement` with the coefficients of `QD.M7.centredCircNoise` etc.), almost surely `I(t)` has both sums zero for all
`t ≥ s_in` (`QD.HasZeroSums`; the stochastic integral is determined up to indistinguishability, hence almost surely).

Uses: Lemma 13.8 (relative norm of a centered increment via Proposition 6.10). Not vacuous: as `QD.Increments.Stmt`.
Words of the proof: Lemma 6.3 at each root; (7.7); Step 1 ((7.37)). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ L₀ ε₂₀ : ℝ, 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  -- the spectral parameters, signs and grid, prescribed at the start
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) → ∀ 𝒢 : Finpartition Λ,
  -- the deterministic interval `[s_in, s']` with `h₀ ≤ h ≤ 2h₀`
  ∀ (sIn s' : ℝ≥0) (h₀ : ℝ), sIn ≤ s' → (s' : ℝ) ≤ 1 → (η = 0 → (s' : ℝ) < 1) →
    (∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, sIn ≤ σ ω) →
  ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gf : ℂ → ℝ≥0 → Ω → Λ → ℂ) (υ : ℝ≥0 → Ω → ℝ)
    (υstar : Ω → ℝ),
    let S := walkMatrix c Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let R := M3.lengthR L ν₀
    let 𝒬 := cellAverage 𝒢
    let h : ℝ≥0 → ℝ := fun t => heightLength (1 - t) η
    let ζ₁ : ℂ := ⟨E₁, η⟩
    let ζ₂ : ℂ := ⟨E₂, η⟩
    let mζ : ℂ → ℂ := fun ζ => if 0 < η then scStieltjes ζ else mscBoundary ζ.re
    let Gf : ℂ → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ζ t ω => shiftedResolvent (H' t ω) S t ζ (gf ζ t ω)
    -- the pair: `G₁ = G(z₁)` or `G(z̄₁)^*`, the same for `G₂`
    let G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => if up₁ then Gf ζ₁ t ω else (Gf ζ₁ t ω)ᴴ
    let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => if up₂ then Gf ζ₂ t ω else (Gf ζ₂ t ω)ᴴ
    let z₁ : ℂ := if up₁ then ζ₁ else starRingEnd ℂ ζ₁
    let z₂ : ℂ := if up₂ then ζ₂ else starRingEnd ℂ ζ₂
    let m₁ : ℂ := if up₁ then mζ ζ₁ else starRingEnd ℂ (mζ ζ₁)
    let m₂ : ℂ := if up₂ then mζ ζ₂ else starRingEnd ℂ (mζ ζ₂)
    let g₁ : ℝ≥0 → Ω → Λ → ℂ := fun t ω x => if up₁ then gf ζ₁ t ω x else starRingEnd ℂ (gf ζ₁ t ω x)
    let g₂ : ℝ≥0 → Ω → Λ → ℂ := fun t ω x => if up₂ then gf ζ₂ t ω x else starRingEnd ℂ (gf ζ₂ t ω x)
    let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G₁ t ω) (G₂ t ω)
    let realPair : Prop := η = 0 ∧ E₁ = E₂ ∧ up₁ = true ∧ up₂ = false
    let vR : ℂ := vStarPair (mscBoundary E₁) (starRingEnd ℂ (mscBoundary E₁))
    -- the stopped interval `[s_in, σ ∧ s']`
    let σ' : Ω → ℝ≥0 := fun ω => min (σ ω) s'
    let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ σ' ω
    Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) →
    (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), StronglyAdapted ℱ (gf ζ) ∧ ∀ ω, ContinuousOn (fun t => gf ζ t ω) (Set.Icc sIn (σ' ω))) →
    Measurable[ℱ sIn] υstar → (∀ ω, 0 < υstar ω ∧ υstar ω ≤ 1) →
    -- (7.1), (7.2) at each parameter, and the distances, up to the stopping time
    (∀ t ω, live t ω → 0 < υ t ω ∧ υ t ω ≤ υstar ω ∧
      (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), M4.IsStabilityBranch (H' t ω) S t ζ (gf ζ t ω) ∧
        M3.FourthPowerHyp (υ t ω) (h t) (Gf ζ t ω) ∧ M3.DataBounds S t η (mζ ζ) n L R ε₂ (Gf ζ t ω) (gf ζ t ω) ∧
        distFromWalk S 𝒬 t ζ (starRingEnd ℂ ζ) (mζ ζ) (starRingEnd ℂ (mζ ζ)) (gf ζ t ω)
          (fun x => starRingEnd ℂ (gf ζ t ω x)) (twoRes (Gf ζ t ω) (Gf ζ t ω)ᴴ) ≤ ENNReal.ofReal ε₂) ∧
      (up₁ = up₂ → distSame (1 - t) η (X t ω) (walkKernel S t m₁ m₂) ≤ ε₂) ∧
      (up₁ ≠ up₂ → distFromWalk S 𝒬 t z₁ z₂ m₁ m₂ (g₁ t ω) (g₂ t ω) (X t ω) ≤ ENNReal.ofReal ε₂) ∧
      (realPair → relError S (1 - t) (realT 𝒬 t E₁ (gf ζ₁ t ω)) (X t ω) ≤ ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, rmsDeviation Q (fun x => (((gf ζ₁ t ω x).im : ℝ) : ℂ)) vR ≤ ε₂)) →
    ∀ 𝒮 : Finset (Root Λ),
      (up₁ ≠ up₂ → ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ'
          (fun ι t ω => M7.centredCircNoise S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) ι)
          (fun t ω => ∑ r ∈ 𝒮, M7.centredCircRootDrift S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) r) I →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → HasZeroSums (I t ω)) ∧
      (realPair → ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ'
          (fun ι t ω => M7.comparisonNoise S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) ι)
          (fun t ω => ∑ r ∈ 𝒮, M7.comparisonRootDrift S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) r) I →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → HasZeroSums (I t ω))

end QD.M3RelincrementClaim
