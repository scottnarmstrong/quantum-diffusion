module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto
public import QD.Defs.Setting.Inputs

/-!
# Proposition 7.1: the exact statement

 .
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.Increments

/-- **Proposition 7.1** (setting §7.1; (7.4); proof Proposition 7.1).

Setting, written out: `c_*`, `I = [a, b]`, the cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `M ≥ 1`, `L ≥ L₀`,
`0 < ν₀ ≤ 10⁻¹⁶`, `R = L^{ν₀}`; the upper parameters `ζᵢ = Eᵢ + iη` with signs (`G₁ = G(ζ₁)` or `G(ζ̄₁)^*` = `G(ζ₁)^*`; opposite
signs only as upper-then-lower, `up₁ = false → up₂ = false`); the grid `𝒢` (`𝒬 = QD.cellAverage 𝒢`); "a deterministic interval
starting at `s_in` on which `h₀ ≤ h ≤ 2h₀`" and "a deterministic horizon `s'` in the interval, with `s' < 1` if `η = 0`": `[s_in, s']`
with `h₀ ≤ h ≤ 2h₀`; the Brownian family (`QD.IsBrownianFamily`, cube directions `W ι.toLattice`) and `H'_s = H'_{s_in} + ∑_ι V_ι(W_ι(s)
- W_ι(s_in))` with `H'_{s_in}` Hermitian, known at `s_in`; "We work up to a common stopping time": `σ`, capped at `s'` (`σ' = σ ∧ s'`);
"with `υ` allowed to vary and bounded above by `υ_* ≤ 1` known at the start": `0 < υ ≤ υ_*`, `υ_*` `ℱ_{s_in}`-measurable; the trace
fields adapted, continuous on the stopped interval, on the branch at each parameter.

Constants: `C, c` (`c'`), `L₀`, `ε₂₀` depend on `I, c_*`; `b = CR^{2000}(√(wυ_*) + υ_*)` with the same `C`
(`QD.M3.incrementBound`).

Clause map (paper clause; Lean form; difference and reason):
* "assume (7.1) and (7.2) for each parameter": `QD.M3.FourthPowerHyp (υ t) (h t)` and `QD.M3.DataBounds` (with
  `m(ζ)`, `ε₂`) at `ζ₁, ζ₂` at every time of the stopped interval. "with (7.14) through the retained orders": the retained
  order is zero ("We may retain only order zero when estimating the increments", §7.1), where (7.14) with `C_q = 1`, `𝖿 = 1`
  follows from (7.2) by Lemma 7.2 (A); it is not repeated (the statement is not weaker).
* "Up to the stopping time we require the distances (5.28) to the reference to be at most `ε₂` for the pair under
  consideration and for the conjugate pair at each parameter": opposite signs `QD.distFromWalk` at `(z₁, z₂)`; equal signs
  `QD.distSame` (`(τ + η)‖X - K‖`, `K = K_s(z₁, z₂)`); the conjugate pair `(ζ, ζ̄)` at each parameter with `X⁺`. "For a real
  conjugate pair we use the relative error (5.36) and the largest root mean square of `Im g - v_*(E)𝟙` over the grid cells,
  both at most `ε₂`": `QD.relError` with `QD.realT`, `QD.rmsDeviation` over `𝒢.parts`.
* "Let `w ≥ 1`. … For each box of roots and for the whole cube, outside an event of probability at most `Cn³e^{-cw}`, the increments
  of `h₀⁻²𝒴` and the applicable centered matrices have operator norm at most `b` on every subinterval up to `s'`": for every group `𝒮`
  of roots (boxes and the whole cube included), every increment process `I` from `s_in` over `𝒮` up to `σ'`
  (`QD.M3.IsGroupIncrement`, "the integral of the noise in their directions and of their contributions to the drift, including the
  quadratic terms in Itô's formula", §7.1) with the coefficients of `𝒴 = (1 - (s' - s)XS)⁻¹X` (`QD.M7.contNoise`,
  `QD.M7.contRootDrift`, (6.9)) scaled by `h₀⁻²`, of `C°_{τ'}` at `(v, 𝒴)` for opposite signs (`QD.M7.centredCircNoise`,
  `…RootDrift`, `Δ = (z₁ - z₂)/(2i)`), and of `𝒞_{τ'}` for a real conjugate pair (`QD.M7.comparisonNoise`, `…RootDrift`, `Δ = 0`,
  `v_* = v_*(E)`), satisfies `P(A ∩ {sup_{s_in ≤ t₁ ≤ t₂ ≤ σ'} ‖I(t₂) - I(t₁)‖ > b}) ≤ Cn³e^{-cw}P(A)` for every `A ∈ ℱ_{s_in}` ("All
  probabilities for this interval are conditional on the information at `s_in`"). Every group: the lemmas used (Lemma 7.7,
  Lemma 7.8) hold for every group, and later sections apply the proposition to boxes of roots (recorded as a reading).
* "For each fixed block `(x, y)` of `G`, outside an event of probability at most `Ce^{CM-cw}`, on every such subinterval
  `‖(G_{s₂} - G_{s₁})_{xy}‖ ≤ CR^{200}υ_*(1 + √(w/M))`": at each parameter `ζ`, conditional form.
* on the
  stopped interval `1 - (s' - s)X_sS` is invertible (the continuation is defined), and for a real conjugate pair
  `1 + τ'𝒴(1 - S)` is invertible (`𝒞_{τ'}` is defined), so the coefficient maps are not junk.

Uses: Lemma 13.8 (§13), Proposition 11.5 (§11, with `w = J^{0.00005}`): increments of `h₀⁻²𝒴`, `C°`, `𝒞` over boxes of
roots and the whole cube, conditional on `ℱ_{s_in}`; block changes for `g`.

Not vacuous: the setting is satisfiable (constant input before `s_in`, a Brownian family, `σ = s_in`); the conclusions are about
genuine Itô integrals (`QD.IsItoIntegral`), the coefficient maps defined.

Words of the paper's proof: Step 1 invertibility ((7.7)); Freedman's inequality for the martingale part with the brackets of
Lemma 7.7; Lemma 7.8 and Lemma 7.5 for the drifts; nets in time and a union bound over `n³` boxes; Proposition 6.10;
Lemma 6.3; the block change from Lemma 7.2 and Lemma 7.3. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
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
    ∀ w : ℝ, 1 ≤ w →
    let bnd : Ω → ℝ := fun ω => M3.incrementBound C R w (υstar ω)
    let big : (ℝ≥0 → Ω → Matrix Λ Λ ℂ) → Set Ω := fun I =>
      {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧ bnd ω < matOpNorm (I t₂ ω - I t₁ ω)}
    -- the continuation and the real transfer are defined on the stopped interval
    (∀ t ω, live t ω → IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (X t ω * cplx S)) ∧
      (realPair → IsUnit (1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
        (continuation S ((s' : ℝ) - t) (X t ω) * (1 - cplx S))))) ∧
    ∀ 𝒮 : Finset (Root Λ),
      -- the increments of `h₀⁻²𝒴`
      (∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ'
          (fun ι t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s' (G₁ t ω) (G₂ t ω) ι)
          (fun t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • ∑ r ∈ 𝒮, M7.contRootDrift S t s' (G₁ t ω) (G₂ t ω) r) I →
        ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
          P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A) ∧
      -- the increments of `C°_{τ'}` for opposite signs
      (up₁ ≠ up₂ → ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ'
          (fun ι t ω => M7.centredCircNoise S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) ι)
          (fun t ω => ∑ r ∈ 𝒮, M7.centredCircRootDrift S 𝒬 (specGap z₁ z₂) (vStarPair m₁ m₂) t s' (G₁ t ω) (G₂ t ω) r) I →
        ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
          P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A) ∧
      -- the increments of `𝒞_{τ'}` for a real conjugate pair
      (realPair → ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        M3.IsGroupIncrement P ℱ Wc 𝒮 sIn σ'
          (fun ι t ω => M7.comparisonNoise S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) ι)
          (fun t ω => ∑ r ∈ 𝒮, M7.comparisonRootDrift S 𝒬 0 vR t s' (G₁ t ω) (G₂ t ω) r) I →
        ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
          P (A ∩ big I) ≤ ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A) ∧
    -- (7.5) for each fixed block of the resolvent at each parameter
    ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), ∀ x y : Λ, ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
      P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ' ω ∧
          C * R ^ 200 * υstar ω * (1 + √(w / M)) < matOpNorm (block (Gf ζ t₂ ω - Gf ζ t₁ ω) x y)}) ≤
        ENNReal.ofReal (C * Real.exp (C * M - c' * w)) * P A

end QD.Increments
