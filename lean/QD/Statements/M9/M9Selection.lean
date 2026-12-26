module

public import QD.Defs.M9.Event
public import QD.Defs.M6.Initial
public import QD.Defs.M9.Smoothing

/-!
# Lemma 14.6 (a correction supported on few sites): the exact statement

The real parts of `Us` and the energies `Es` lie in the window `[a, b]` bound at the start. This is the paper's fixed bulk
interval `I`, which Proposition 12.3 (used at the proof of Lemma 14.6) needs.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Selection

/-- **Lemma 14.6**, §14.4 (proof Lemma 14.6). parametric
in the strict thresholds, so that it serves both users, Lemma 14.8/Lemma 14.7 (strict values of the proof of Lemma 14.8) and
Lemma 14.16 ("relaxing the preceding bounds by `J_-^{-90}`, including the empirical tests on all the boxes and
(14.16). The bounds in (G1)–(G3) are tests of that lemma").

Clause map (paper clause; Lean form; difference and reason):

* Parameters: the Theorem 3.3 prefix Σ, giving `ν₀ = p.ν₀`, `B_s = p.Bs`, `C_pr`, `C_emp`, `q₀ = p.q₀`, `B = p.B`.
* "`J_-^{90} ≤ n`, `M, log(n + M) ≤ J_-^{ν₀}` and `1 ≪ u ≤ J_-`, with `J_-` sufficiently large": `∃ u₀ J₀` after Σ,
  `∀ J_- ≥ J₀`, `∀ u` with `u₀ ≤ u ≤ J_-` (`J₀` uniform in `u`: the users take `u = Θ`, `Θ_sel` growing with the level; the proof
  needs only `u ≤ J_-` and `J_-` large); `QD.M6.IsInitialSetup p.ν₀ J_- n M` (it contains `n ≥ J_-^{90}`,
  `max(M, log(n + M)) ≤ J_-^{ν₀}`, and the standing `J ≥ 2`, `0 < ν₀ ≤ 10^{-16}` of Definition 10.2).
* Standing: (C3) with `c_*`; a cube `Λ` of side `n`; `W` a Brownian family; `H = H^Λ_{s_{J_-}} = QD.hermitianBM S W s_{J_-}`.
* "the initial estimates of Proposition 11.1 for finitely many prescribed parameters": finite lists `Us` of upper parameter sets
  (each `QD.M6.IsInitialParams J_- n U`) and `Es` of real energies (`|E| < 2`), on a grid `𝒢` of level `ℓ_{J_-}`
  (`QD.IsGridOfLevel`, "cell sides at most `CJ`").
* "At a tested real parameter we may include the box estimates of (G2) and a bound on `‖ℱ - ℱᵗ‖` after deterministic continuation
  to a prescribed finite length": a flag `ext : Bool`; when `ext`, every `E ∈ Es` also carries `QD.RegularG2 S C_emp J_- E a`
  (boxes of sides `≥ ℓ_{J_-}`) and, for the prescribed length `J_+` with `J_- ≤ J_+ ≤ J_-^{B}`, the continuation factor invertible
  and `‖ℱ - ℱᵗ‖ ≤ κ`, `ℱ = QD.continuedTransfer S J_- J_+ X⁺`.
* The tested family `Est R μ σ ρ δ a κ` is Definition 10.2 written out (as `QD.M6.InitialEstimateUpper/Real`, clause for clause,
  through `CrudeBoundsCore`, `ExcessesAtMost`, `distFromWalk`, `distSame`, `relError`, `rmsDeviation`, `displacementError`) with
  its thresholds as variables: crude constant `R` (matrix, profile and diagonal bounds; lower bounds tested by the reciprocal
  `R⁻¹`), excesses, distances and cell rms `μ`, the real same-sign error `σ`, the real relative error `ρ`, displacement `δ`, and the
  optional `a`, `κ`. At proof of Lemma 14.8 `σ = ρ = μ`; (G1)/(G3) use `σ = M^{-0.43}`, `ρ = 𝖾_{j-1}`.
* "Relax every bound by at least `J_-^{-90}` within the hypotheses of Proposition 11.1, testing lower bounds by
  reciprocals": strict `(R, μ, σ, ρ, δ, a, κ)` and relaxed `(R', μ', σ', ρ', δ', a', κ')` with every upper threshold increased by at
  least `J_-^{-90}` and `R'⁻¹ ≤ R⁻¹ - J_-^{-90}`; "within the hypotheses" of Proposition 11.1 ("Assume the initial estimate of
  Definition 10.2 with `μ ≤ μ₀`" ): its threshold `∃ μ₀ ∈ (0, 1]` after Σ, and `μ', σ', ρ' ≤ μ₀`, `R' ≤ J_-^{ν₀}`,
  `δ' ≤ 1/4`, `1 ≤ R`, `0 ≤ ρ` (the users' thresholds are `O(M^{-0.40})`).
* "Suppose they hold jointly with probability greater than `1/4`": `1/4 < P{ω | Est strict (H ω)}`.
* "Outside probability `e^{-4u}` there is a range-one Hermitian `V`, measurable in `H^Λ_{s_{J_-}}`, such that `H - V` satisfies
  the relaxed bounds and (14.7)": `∃ V_sel` with `Measurable V_sel`, `V = V_sel(H)`, and outside `P`-probability `e^{-4u}`:
  `V` Hermitian of range one (`QD.IsRangeOne`), `Est relaxed (H - V)`, and a site set `A` with `V = P_A V P_A` (every nonzero entry
  has both sites in `A`; the paper's `𝒜` is contained in `A`), `|A| ≤ J_-^{B_s}`, `‖V‖ ≤ 2J_-`.

Not vacuous: on the event of the strict bounds `V = 0` works; the proof of Lemma 14.8 values `(J_-^{0.8ν₀}, M^{-0.40}, M^{-0.40},
M^{-0.40}, 1/5)` → `(J_-^{ν₀}, 2M^{-0.40}, 2M^{-0.40}, 2M^{-0.40}, 1/4)` satisfy the margins.

Uses: Proposition 5.1 (measurable positive branch), Proposition 12.3; external: Gaussian isoperimetry (Borell, Sudakov–Tsirelson).
Used by: Lemma 14.7, Lemma 14.16 (their statements carry its input or output as their own clauses, no import). -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧ ∃ u₀ J₀ : ℝ, ∀ Jm : ℝ, J₀ ≤ Jm → ∀ u : ℝ, u₀ ≤ u → u ≤ Jm → ∀ (n M : ℕ), M6.IsInitialSetup p.ν₀ Jm n M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢 →
  ∀ (Us : List (List ℂ)) (Es : List ℝ), (∀ U ∈ Us, M6.IsInitialParams Jm n U) → (∀ U ∈ Us, ∀ z ∈ U, z.re ∈ Set.Icc a b) →
    (∀ E ∈ Es, E ∈ Set.Icc a b) →
  ∀ (ext : Bool) (Jp : ℝ), Jm ≤ Jp → Jp ≤ Jm ^ p.B →
  ∀ R μ σ ρ δ a κ R' μ' σ' ρ' δ' a' κ' : ℝ, 1 ≤ R → R' ≤ Jm ^ p.ν₀ → R⁻¹ - R'⁻¹ ≥ Jm ^ (-90 : ℝ) →
    R' - R ≥ Jm ^ (-90 : ℝ) → μ' - μ ≥ Jm ^ (-90 : ℝ) → σ' - σ ≥ Jm ^ (-90 : ℝ) → ρ' - ρ ≥ Jm ^ (-90 : ℝ) →
    δ' - δ ≥ Jm ^ (-90 : ℝ) → a' - a ≥ Jm ^ (-90 : ℝ) → κ' - κ ≥ Jm ^ (-90 : ℝ) →
    0 ≤ ρ → μ' ≤ μ₀ → σ' ≤ μ₀ → ρ' ≤ μ₀ → δ' ≤ 1 / 4 →
    let S := walkMatrix c Λ
    let s := timeOf Jm
    let τ := tauOf Jm
    let 𝒬 := cellAverage 𝒢
    let Gs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun H' z g => shiftedResolvent H' S s z g
    let Est : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun R μ σ ρ δ a κ H' =>
      H'.IsHermitian ∧ IsRangeOne H' ∧
      (∀ U ∈ Us, ∃ gU : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H' S s z (gU z)) ∧
        (∀ z ∈ U, CrudeBoundsCore Cpr p.q₀ Jm R H' (Gs H' z (gU z))) ∧
        (∀ z ∈ U, ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → ExcessesAtMost Cemp μ Q (Gs H' z (gU z)) (gU z)) ∧
        (∀ z₁ ∈ U, ∀ z₂ ∈ U,
          distFromWalk S 𝒬 s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gU z₁) (fun x => conj (gU z₂ x))
              (twoRes (Gs H' z₁ (gU z₁)) (Gs H' z₂ (gU z₂))ᴴ) ≤ ENNReal.ofReal μ ∧
          distSame τ z₁.im (twoRes (Gs H' z₁ (gU z₁)) (Gs H' z₂ (gU z₂)))
              (walkKernel S s (scStieltjes z₁) (scStieltjes z₂)) ≤ μ) ∧
        ∀ z ∈ U, ∀ i, displacementError τ z.im i (twoRes (Gs H' z (gU z)) (Gs H' z (gU z))ᴴ)
            (walkKernel S s (scStieltjes z) (scStieltjes (conj z))) ≤ δ) ∧
      (∀ E ∈ Es, ∃ g : Λ → ℂ, IsPositiveBranch H' S s E g ∧
        CrudeBoundsCore Cpr p.q₀ Jm R H' (Gs H' (E : ℂ) g) ∧
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast Jm Q → ExcessesAtMost Cemp μ Q (Gs H' (E : ℂ) g) g) ∧
        distSame τ 0 (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)) (walkKernel S s (mscBoundary E) (mscBoundary E)) ≤ σ ∧
        IsUnit (1 + ((τ : ℝ) : ℂ) • (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ * (1 - cplx S))) ∧
        relError S τ (realT 𝒬 s E g) (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ) ≤ ENNReal.ofReal ρ ∧
        (∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ μ) ∧
        (∀ i, displacementError τ 0 i (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ)
            (walkKernel S s (mscBoundary E) (conj (mscBoundary E))) ≤ δ) ∧
        (ext = true → RegularG2 S Cemp Jm E a H' g ∧
          IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ * cplx S)) ∧
          matOpNorm (continuedTransfer S Jm Jp (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ) -
            (continuedTransfer S Jm Jp (twoRes (Gs H' (E : ℂ) g) (Gs H' (E : ℂ) g)ᴴ))ᵀ) ≤ κ))
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W s.toNNReal ω
    1 / 4 < P {ω | Est R μ σ ρ δ a κ (H ω)} →
    ∃ Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Measurable Vsel ∧
      P {ω | ¬ ((Vsel (H ω)).IsHermitian ∧ IsRangeOne (Vsel (H ω)) ∧
          Est R' μ' σ' ρ' δ' a' κ' (H ω - Vsel (H ω)) ∧
          ∃ A : Finset (Fin 3 → ℤ), (∀ x y : Λ × Fin M, Vsel (H ω) x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A) ∧
            (A.card : ℝ) ≤ Jm ^ p.Bs ∧ matOpNorm (Vsel (H ω)) ≤ 2 * Jm)} ≤
        ENNReal.ofReal (Real.exp (-4 * u))

end QD.M9Selection
