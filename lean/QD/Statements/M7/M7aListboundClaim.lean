module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band

/-!
# Claim `M7aListboundClaim` (prescribed lists in the continuation estimate): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M7aListboundClaim

/-- **Claim `M7aListboundClaim`**, §11.1 (proved proof of Proposition 11.1).

"For a prescribed list of spectral parameters, final times and starting times of size polynomial in `n+M`, the probability of
failure is at most `exp(-J^{0.00002})`, conditionally for common initial data. At separate starts we bound the probability of each
failure intersected with the event that the corresponding initial estimate holds."

Clause map (paper clause; Lean form; difference and reason):

* The constants, their order, the setting and the events `Init`, `Good` of each member of the list are exactly those of
  `QD.Propagation.Stmt` (see its clause map; it includes the path norms, block changes and inverse trace
  Jacobian, and the distance coefficient `C_dist` chosen before `q_*`), with the same `C_dist`, `C`, `δ`, `M₁` (chosen before the
  list); the list members share the
  cube `Λ`, the field `c`, `M`, the further families and the Brownian family `W`, and each has its own length `J_k ≥ L` (the common
  scale `L`), grid, height `η_k`, parameters `U_k`, error `μ_k ≤ μ₀`, start `s_{J_k}`, final time, input path `H'_k` from
  `s_{J_k}` and time `s_{a,k}` of the continuation error.
* "of size polynomial in `n + M`": `∀ deg ≥ 0, ∃ M₀ L₀`, lists of `K ≤ (n + M)^{deg}` members (`L₀` depends on `deg`).
* "conditionally for common initial data" and "at separate starts ... intersected with the event that the corresponding initial
  estimate holds": for every deterministic `s₀` not after any start and every `A ∈ ℱ_{s₀}`,
  `P(A ∩ ⋃_k (Init_k ∩ ¬Good_k)) ≤ exp(-L^{0.00002}) P(A)`. With all starts equal to `s₀` this is the conditional bound for common
  initial data; with `A = Ω` it is the bound of the union of the failures intersected with their initial events (proof of
  Proposition 11.1).

Uses: Lemma 18.3, Lemma 18.6 (§18.1 "Its conditional failure probability for the list"), also proof of Lemma 15.5,
Lemma 14.16 (lists at one start).

Not vacuous: `K = 0`, or one member satisfying the hypotheses of Proposition 11.1.

Words of the paper's proof: conditional union bound `∑_j E[1_{Ω_j} P(ℬ_j | 𝒢_j)] ≤ C(n+M)^C exp(-J^{0.00003})`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ Cdist : ℝ, 0 < Cdist ∧
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∃ Cfam₀ : ℕ → ℝ,
  ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ C : ℝ, 0 < C ∧ ∃ δ M₁ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δ ε) ∧
  ∀ deg : ℝ, 0 ≤ deg →
  ∃ M₀ L₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ L : ℝ, L₀ ≤ L →
  ∀ n : ℕ, ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ K : ℕ, (K : ℝ) ≤ ((n : ℝ) + M) ^ deg →
  ∀ (Jk : Fin K → ℝ) (𝒢k : Fin K → Finpartition Λ) (ηk μk : Fin K → ℝ) (Uk : Fin K → List ℂ)
    (sJk sFk sak : Fin K → ℝ≥0) (H'k : Fin K → ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
  (∀ k : Fin K,
    L ≤ Jk k ∧ M6.IsInitialSetup ν₀ (Jk k) n M ∧ (M3.gridDiameter (𝒢k k) : ℝ) ≤ Cgrid * Jk k ∧
    ((ηk k = 0 ∧ ∃ E : ℝ, Uk k = [(E : ℂ)]) ∨
      (0 < ηk k ∧ M6.IsInitialParams (Jk k) n (Uk k) ∧ ∀ z ∈ Uk k, z.im = ηk k)) ∧
    (∀ z ∈ Uk k, z.re ∈ Set.Icc a b) ∧ 0 < μk k ∧ μk k ≤ μ₀ ∧
    (sJk k : ℝ) = timeOf (Jk k) ∧ (sFk k : ℝ) = M7.finalTime n (ηk k) ∧
    IsBrownianInterval ℱ (walkMatrix c Λ) W (H'k k) (sJk k) (sFk k) ∧ (∀ ω, IsRangeOne (H'k k (sJk k) ω)) ∧
    sJk k ≤ sak k ∧ sak k ≤ sFk k) →
    let S := walkMatrix c Λ
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
    let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun t H z g => shiftedResolvent H S t z g
    let Init : Fin K → Ω → Prop := fun k ω =>
      if ηk k = 0 then ∃ E : ℝ, Uk k = [(E : ℂ)] ∧
        M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ (Jk k) (μk k) (𝒢k k) E (H'k k (sJk k) ω)
      else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ (Jk k) (μk k) (𝒢k k) (Uk k) (H'k k (sJk k) ω)
    let Good : Fin K → Ω → Prop := fun k ω =>
      let J := Jk k
      let 𝒢 := 𝒢k k
      let η := ηk k
      let U := Uk k
      let μ := μk k
      let sJ := sJk k
      let sF := sFk k
      let sa := sak k
      let H' := H'k k
      let R : ℝ := J ^ ν₀
      let 𝒬 := cellAverage 𝒢
      let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
      let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
        fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
      -- the solutions exist throughout
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H' s ω) S s z g) ∧
      -- the path norms (11.7)
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → M7.PathNormBound R (H' s ω)) ∧
      -- the block changes (Proposition 11.5 (a) summed, Proposition 11.6)
      (∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
        Br s₁ (H' s₁ ω) g₁ → Br s₂ (H' s₂ ω) g₂ → ∀ z ∈ U, ∀ x y : Λ,
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤
            J ^ (0.00004 : ℝ) * hgt s₁ ^ (-(1 / 2 : ℝ)) ∧
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ))) ∧
      ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ g₀ gs ga : ℂ → Λ → ℂ,
        Br sJ (H' sJ ω) g₀ → Br s (H' s ω) gs → Br sa (H' sa ω) ga →
        let G := fun z => Gof s (H' s ω) z (gs z)
        let G₀ := fun z => Gof sJ (H' sJ ω) z (g₀ z)
        let Ga := fun z => Gof sa (H' sa ω) z (ga z)
        -- distances, opposite and equal signs
        (∀ z₁ ∈ U, ∀ z₂ ∈ U,
          distFromWalk S 𝒬 s z₁ (conj z₂) (msc z₁) (mscLow z₂) (gs z₁) (fun x => conj (gs z₂ x))
              (twoRes (G z₁) (G z₂)ᴴ) ≤ ENNReal.ofReal (Cdist * μ + C * J ^ (-0.1 : ℝ)) ∧
          distSame (1 - s) η (twoRes (G z₁) (G z₂)) (walkKernel S s (msc z₁) (msc z₂)) ≤
            Cdist * (hgt sJ / hgt s) ^ 2 * μ + C * J ^ (-0.1 : ℝ)) ∧
        -- the inverse trace Jacobian (11.13)
        (∀ z ∈ U, IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (G z) (G z) * cplx S)) ∧
          normInfInf (traceSolve S s (G z)) ≤ C * R ^ 10) ∧
        -- at a real parameter: cell root mean squares and the relative error
        (η = 0 → ∀ E : ℝ, U = [(E : ℂ)] →
          IsUnit (realT 𝒬 s E (gs E)) ∧
          IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (G E) (G E)ᴴ * (1 - cplx S))) ∧
          (∀ Q ∈ 𝒢.parts, rmsDeviation Q (gs E) (mscBoundary E) ≤ C * μ + C * J ^ (-0.1 : ℝ)) ∧
          relError S (1 - s) (realT 𝒬 s E (gs E)) (twoRes (G E) (G E)ᴴ) ≤
            relError S (1 - sJ) (realT 𝒬 sJ E (g₀ E)) (twoRes (G₀ E) (G₀ E)ᴴ) +
              ENNReal.ofReal (C * J ^ (-0.1 : ℝ))) ∧
        -- the displacement errors
        (∀ z ∈ U, ∀ i : Fin 3,
          displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (msc z) (mscLow z)) < 1 / 2) ∧
        (∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → J ^ (40 : ℝ) ≤ hgt s → ∀ z ∈ U, ∀ i : Fin 3,
          displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (msc z) (mscLow z)) ≤ ε) ∧
        -- the orbital tests for the continuation
        (∀ z ∈ U, M4.ContinuationTests 1 S (g₀ z) (G₀ z) (G z) n J η s sJ sF qStar Cd further) ∧
        -- the continuation error from `s_a`
        (sa ≤ s → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
          let Xo := twoRes (G z₁) (G z₂)ᴴ
          let Xoa := twoRes (Ga z₁) (Ga z₂)ᴴ
          let Xs := twoRes (G z₁) (G z₂)
          let Xsa := twoRes (Ga z₁) (Ga z₂)
          IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xoa * cplx S)) ∧ IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xsa * cplx S)) ∧
          M7.contErrorSame S s sa η Xs Xsa ≤ C * hgt sa ^ (-0.1 : ℝ) ∧
          (0 < η → M7.contErrorOpp S 𝒬 s sa (specGap z₁ (conj z₂)) (vStarPair (msc z₁) (mscLow z₂))
              (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
            ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))) ∧
          (η = 0 →
            IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xo * (1 - cplx S))) ∧
            IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xoa * (1 - cplx S))) ∧
            M7.contErrorReal S 𝒬 s sa (vStarPair (msc z₁) (mscLow z₂))
                (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
              ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))))
    ∀ s₀ : ℝ≥0, (∀ k : Fin K, s₀ ≤ sJk k) → ∀ A : Set Ω, MeasurableSet[ℱ s₀] A →
      P (A ∩ {ω | ∃ k : Fin K, Init k ω ∧ ¬ Good k ω}) ≤ ENNReal.ofReal (Real.exp (-(L ^ (0.00002 : ℝ)))) * P A

end QD.M7aListboundClaim
