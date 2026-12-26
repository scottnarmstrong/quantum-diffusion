module

public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Law
public import QD.Defs.M8.Insertion
public import QD.Defs.M8.Weight
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Bounds
public import QD.Defs.M3.Band
public import QD.Defs.M3.Families
public import QD.Defs.M2.Directions

/-!
# Claim `M8O11Claim` ((8.11) with a strict margin): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8O11Claim

/-- **Claim `M8O11Claim`**, §13.5 ("We deduce (8.11) with a strict margin").

"For `0 < a = |k'| < q_*` divide the left side by `h² Im g_{s₀,y}`. ... The resulting bound is
`CR⁴ℓ_in^{-2·10^{-8}a} + C(R²ℓ_in^{-2·10^{-8}})^{1-a/q_*} = o(1)`. Since `q_*` is fixed and `h ≤ h̃`, this is strictly sufficient
for the coefficient `3^{-2q_*}/100` in (8.11). At the first correction the same conclusion follows from Lemma 13.4 and
(13.17)."

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13 (§13.1) as in `QD.Box.Stmt`: (C3) with `0 < c_* ≤ 1/12`, `E ∈ I = [a, b] ⊂ (-2, 2)`,
  `M8.IsSetup M b₁ b₂ c_box Θ ℓ`, `k = ⌊Θ^{1/4}⌋ ≥ 1`, the cube `Λ` of side `n = ⌈ℓ^{100}⌉` (`[Nonempty Λ]`, needed by the
  `ℓ^p → ℓ^q` norms; a cube of side `n ≥ 1` is nonempty), the observation cube `Λ_obs ⊆ Λ` of side `n_obs`, the prescribed grid
  (cells of diameter `≤ C_grid ℓ_in`, averaging matrix `𝒬`), `S = walkMatrix c Λ`, `ℓ_in = M8.ellIn M Θ`, `R = ℓ_in^{10^{-16}}`,
  `s₀ = 1 - ℓ_in^{-2}`, `s_fin = 1 - ℓ^{-2}`, the parameters `z_j = M8.param E ℓ j` (`0 ≤ j ≤ j_fin`), `h_j = (1 - s + η_j)^{-1/2}`,
  `h̃ = (1 - s)^{-1/2}`.
* Constants (§13.2): `C_pr ≥ 1` first (`C_grid` only after `c_box`, as in `QD.Box.Stmt`: `μ`, `μ₀`, `q_*`
  depend only on `I, c_*` and the orders ); the box constants `0 < c₁ ≤ 1/2`, `C₁ ≥ 3` of "side lengths
  comparable to `h̃`"; "Choose `μ`
  so small depending only on `I, c_*` ... Take `μ ≤ 1/16`": `∃ μ_max ∈ (0, 1/16], ∀ μ ≤ μ_max`; "`μ₀` sufficiently small that
  `Cμ₀ < μ/2` ... and `4μ₀ ≤ inf_j Im msc(z_j)`": `∃ μ₀_max < μ, ∀ μ₀ ≤ μ₀_max`; (13.10):
  `C_vol` "depending only on `b₂`" and the integer orders are quantified (`∀ C_vol`, `q_pol ≥ 2·10⁵C_vol`), "`q_*` also
  sufficiently large after `q_pol`": `∃ q*₀, ∀ q_* ≥ q*₀`, then `q_in`, `c_box`; the inequalities of (13.10) at the data
  are the hypothesis `M8.Orders M Θ ℓ ℓ_in n C_vol q_pol q_* q_in`. "For large `ℓ_in`" is `∃ M₀, ∀ M ≥ M₀` (`ℓ_in ≥ M^{10^{-9}}`
  grows with `M`; "only the threshold for `M` may depend on `c_box`").
* The comparison under the conditioned law (§13.2): a Brownian family `W` with the path `H_s = hermitianBM S W s`;
  an event `F` with `P F ≠ 0` and `P' = P[|F]` (Mathlib's conditional measure; in the proof of Proposition 13.2 `F` is the failure
  event,
  but the statement holds for every such `F`, the proofs using only the representation below); `(ℱ', Ŵ, Ḣ)` with
  `M8.IsLawDrift P' ℱ ℱ' S W Ŵ Ḣ s_fin` ((13.8): `Ŵ` Brownian under `P'`, `Ḣ` adapted, Hermitian of range one,
  `H = Ĥ + ∫Ḣ`); `Ĥ_s = hermitianBM S Ŵ s`; the initial trace fields `g₀ ω j`; the inserted corrections `Ỹ'` adapted to `ℱ'`
  ("chosen from the information through that time", §13.2) and following the rule of §13 sample by sample
  (`M8.IsCorrectionRule` with the constants `c₁, C₁`; its existence is the `M8CorrectionRuleClaim`).
* Time-sides: `(t, false)` is the left limit `t⁻` (input `M8.comparisonPathLeft`), `(t, true)` the right value `t⁺` (input
  `M8.comparisonPath`); reached: `M8.IsReachedLeft`, `M8.IsReachedRight`. "At all reached times, including the
  corrections": both sides of every `t ∈ [s₀, s_fin]`. The
  shifted resolvent at a side is recomputed from its input; bounds are stated for every upper solution there
  (unique by Proposition 5.1).
* "Outside an event of `P'`-probability `o(1)`": `∀ ε > 0, ∃ M₀, ∀ M ≥ M₀`, `P'(bad) ≤ ε`, with `P'` the outer measure of the
  set of samples at which some reached side violates the bound ("For a bound at a reached time we estimate the probability of
  reaching that time and violating the bound there", §13.4).
* "(8.11) ... in its stated range": at reached sides with `h̃ ≤ h_jℓ_in^{10^{-8}}` (the range of `M4.JumpWeightedHyp`), for
  `0 < |k| < q_*`, every `y` and both orientations `G' = G, G^*` (as in `M8.StopClausesAt`), the weighted sum (that of
  `M8.JumpWeightedStrict`, with the initial weights `S Im g_{s₀}` and `γ` of (7.16) at the current `h̃`).
* "with a strict margin ... `= o(1)`" after division by `h² Im g_{s₀,y}`: `∀ θ > 0`, the sum is `≤ θ h_j² Im g_{s₀,y}` outside
  `P'`-probability `ε`. Since `h ≤ h̃`, `θ < 3^{-2q_*}/100` gives the strict inequality of `M8.JumpWeightedStrict`.
* The event is that of Lemma 13.9 (whose proof gives the bound); stating it as its own `o(1)` event keeps the hypotheses free of
  Lemma 13.9's conclusion.

Uses: `M8PersistClaim` ("Every quantity in the stopping rule stays strictly below its threshold, including that in (8.11)").

Not vacuous: as Lemma 13.8.

Words of the proof: inside the ball of Lemma 13.9 the squared multiplier `≤ ℓ_in^{-2·10^{-8}a}`; (8.15); (13.22) outside;
interpolation (8.20) with the pure order `q_*`; exiting jump by Lemma 13.7; Lemma 13.4 at the first correction. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∀ θ : ℝ, 0 < θ → ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    let jfin := M8.jFin ℓ ℓin
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
    ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
    ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
      (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
    ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
      (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    -- the two sides of a time (`false`: left limit, `true`: right value) and the input there
    let Reached : Ω → ℝ → Bool → Prop := fun ω t side => if side = true then RR ω t else RL ω t
    let Hside : Ω → ℝ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω t side =>
      if side = true then M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t else M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t
    P' {ω | ∃ t : ℝ, s₀ ≤ t ∧ t ≤ sFin ∧ ∃ side : Bool, Reached ω t side ∧ ∃ j, j ≤ jfin ∧
        heightLength (1 - t) 0 ≤ heightLength (1 - t) (M8.eta ℓ j) * ℓin ^ ((10 : ℝ) ^ (-8 : ℤ)) ∧
        ∃ g : Λ → ℂ, IsUpperSolution (Hside ω t side) S t (M8.param E ℓ j) g ∧
        ¬ (let G := shiftedResolvent (Hside ω t side) S t (M8.param E ℓ j) g
          let h := heightLength (1 - t) (M8.eta ℓ j)
          ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
            ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qStar → ∀ y : Λ,
              ∑ x, M4.weightField S (g₀ ω j) x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
                  M3.jumpDenominators ℓin (heightLength (1 - t) 0) qStar (multiIndexAbs k) ^ 2) *
                (twoRes G' G'ᴴ x y + twoRes G' G'ᴴ y x).re ≤ θ * h ^ 2 * (g₀ ω j y).im)} ≤ ENNReal.ofReal ε

end QD.M8O11Claim
