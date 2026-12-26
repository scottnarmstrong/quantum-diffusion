module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M8.Setup

/-!
# Lemma 14.4 (the initial estimate of the count): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Start

/-- **Lemma 14.4** (setting §14.3; proof Lemma 14.4).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `j ≥ 1` and `IH(j)`; prefix Σ, `∀ C_G`, `∃ D₀min ∀ D₀`, `∀ C_𝖺 C_𝖾`. The count parameters `C_cnt > 0` and
  `c_box > 0` (`Θ = C_cnt log J`, `QD.countTheta`). "the distance and trace tolerances can be any sufficiently small fixed
  constants" and "the profile order is fixed by the tests with jumps": `∀ μ₀ > 0`, `∀ q_in ≥ 1` before `M₀`; the grid
  constant `∃ C₁` before `M₀`.
* The grid: "One grid works for all these parameters, with sides at most `L`": the proof
  chooses the grid, so the statement concludes `∃ 𝒢` (a partition of `Λ'` into boxes of `ℓ^∞` diameter `≤ C₁ℓ_in`, chosen before the
  randomness). Proposition 13.2 takes any grid of diameter `≤ C_grid ℓ_in` (§13.1, "a prescribed grid"), so it accepts this one.
  Read
  with an arbitrary prescribed grid (single sites included), the lemma would require pointwise trace control at every site, which
  the proof does not give: a point of wording.
* "`E_*`": the real part of `QD.normalizedShift J E` ((14.5)), `E ∈ I_j`.
* "If `M ≤ Θ^{10^{-25}}`": `QD.M8.IsSmallOrbitalCase M Θ`.
* "for every prescribed `Θ^{b₁} ≤ ℓ ≤ Θ^{b₂}` and observation cube": `b₁ = p.b₁`, `b₂ = p.b₂` ((14.3)); the cube
  `Λ'` of side `⌈ℓ^{100}⌉` (`QD.M8.sideLength`, setup of §13.1), an observation cube `Λ_obs ⊆ Λ'` of side `n_obs`
  (`QD.M8.nObs`), `ℓ_in = QD.M8.ellIn M Θ`.
* "the joint initial estimate of Proposition 13.2 holds at `E_*` … with probability at least `9/10`":
  `P {¬ QD.M8.InitialEstimate (walkMatrix c Λ') (cellAverage 𝒢) C_pr q_in μ₀ E_* ℓ ℓ_in Λ_obs H^{Λ'}_{s₀}} ≤ 1/10`,
  `s₀ = QD.M8.startTime ℓ_in` (outer measure of the failure set).

Not vacuous: as `QD.Induction.Stmt`; the small-orbital case holds for `M` fixed and `J` large only through `Θ`, and is satisfiable.

Uses: Proposition 14.1/`M9CountstepClaim` (first case: "The probability `9/10` enters the hypothesis of Proposition 13.2").
Words of the proof: `L = Θ^{10^{-9}}`; parameters `√(1-ℓ^{-2})E_* + i2^kℓ^{-2}`; the preceding choice of `J_-` at length `L`
(Lemma 14.3); one grid; profile prefactor `CJ_-^{25}`; Gaussian nets; sum of `O(1 + log ℓ)` exceptions. -/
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
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∀ Ccnt cbox : ℝ, 0 < Ccnt → 0 < cbox →
  ∀ μ₀ : ℝ, 0 < μ₀ → ∀ qin : ℝ, 1 ≤ qin → ∃ C₁ : ℝ,
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
    let J := lengthJ M p.B j
    let Θ := countTheta Ccnt J
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    M8.IsSmallOrbitalCase M Θ →
  ∀ ℓ : ℝ, Θ ^ p.b₁ ≤ ℓ → ℓ ≤ Θ ^ p.b₂ →
    let ℓin := M8.ellIn M Θ
  ∀ Λ' : Finset (Fin 3 → ℤ), IsCubeOfSide Λ' (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ' → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∃ 𝒢 : Finpartition Λ', (∀ Q ∈ 𝒢.parts, IsBox Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ C₁ * ℓin) ∧
    P {ω | ¬ M8.InitialEstimate (walkMatrix c Λ') (cellAverage 𝒢) Cpr qin μ₀ (normalizedShift J E).re ℓ ℓin Λobs
        (hermitianBM (walkMatrix c Λ') W (M8.startTime ℓin).toNNReal ω)} ≤ ENNReal.ofReal (1 / 10)

end QD.M9Start
