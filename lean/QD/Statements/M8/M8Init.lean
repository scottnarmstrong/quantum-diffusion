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
# Lemma 13.4 (the tests before the first correction): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Init

/-- **Lemma 13.4** (proof §13.2).

"On the initial event, before the first correction, all the normalized tests of Definition 8.5 are `o(1)`, uniformly in the
orders through `q_max`. The left side of (8.11) is `o(h²) Im g_{s₀,y}`."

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
* "On the initial event, before the first correction": the input `H₀ = Ĥ_{s₀}` (Hermitian, range one) with
  `M8.InitialEstimate S 𝒬 C_pr q_in μ₀ E ℓ ℓ_in Λ_obs H₀`; `g₀ j` its upper solution at `z_j`; `G = G_{s₀}(z_j)`. The lemma is
  deterministic.
* "all the normalized tests ... are `o(1)`, uniformly in the orders through `q_max`": `∀ θ > 0` (before `M₀`), the tests with
  jumps with right sides multiplied by `θ`, `M4.JumpTests θ … ℓ_in η_j s₀ q_pol q_* q_max` (both orientations, every site and unit
  vector, the tested orders `q_* ≤ |k| ≤ q_max` with (7.16)), at `q_max = q_* + 3·#{corrections at or after s₀}` (the left
  side of `s₀` counts the imminent correction, §13.2), at every `z_j`.
* "The left side of (8.11) is `o(h²) Im g_{s₀,y}`": for `0 < |k| < q_*`, every `y`, and `G' = G, G^*` (the two orientations of
  `M8.StopClausesAt`), the weighted sum of `QD.M8.JumpWeightedStrict` is at most `θ h_j² Im g_{s₀,y}`.
* Added: the
  clauses (i)-(iii) hold strictly at `s₀⁻`, `M8.StopClausesAt … H₀ g₀ s₀ H₀ q_max`. They follow from the two bounds above and
  the initial estimate, since `μ₀ < μ`, the displacement errors are `≤ 1/4`, the block change is `0`, `θ < 1` and `h ≤ h̃`.

Uses: Lemma 13.7 (the four tests at `s₀+`, §13.3), `M8O11Claim` (at the first correction, §13.5), `M8PersistClaim`
(initial ratios below `1/8`), the stopping rule at `s₀⁻`.

Not vacuous: the initial event holds with probability `≥ 9/10` (Proposition 13.2, `M8InitlawClaim`).

Words of the proof: fourth powers summed over shells; the multiplier of (8.1) inside and outside `ℓ_in^{1+10^{-8}}`;
(13.10); the factor of (8.6); exponential decay of `G_{s₀}` by conjugation with `exp(±cR^{-2}ℓ_in^{-2}x_i)`;
(8.18). -/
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
  ∀ θ : ℝ, 0 < θ →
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
    let jfin := M8.jFin ℓ ℓin
    ∀ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₀.IsHermitian → IsRangeOne H₀ →
      M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀ →
    ∀ g₀ : ℕ → Λ → ℂ, (∀ j, j ≤ jfin → IsUpperSolution H₀ S s₀ (M8.param E ℓ j) (g₀ j)) →
    let qm := M8.qMax qStar (M8.correctionsFrom ℓ ℓin s₀)
    (∀ j, j ≤ jfin →
      let G := shiftedResolvent H₀ S s₀ (M8.param E ℓ j) (g₀ j)
      let h := heightLength (1 - s₀) (M8.eta ℓ j)
      -- the normalized tests with jumps are `o(1)`, through the orders `q_max`
      M4.JumpTests θ S (g₀ j) G G ℓin (M8.eta ℓ j) s₀ qpol qStar qm ∧
      -- the left side of (8.11) is `o(h²) Im g_{s₀,y}`, in both orientations
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        ∀ k : Fin 3 → ℕ, 0 < multiIndexAbs k → multiIndexAbs k < qStar → ∀ y : Λ,
          ∑ x, M4.weightField S (g₀ j) x * ((displacementMonomial k (x.1 - y.1) : ℝ) ^ 2 /
              M3.jumpDenominators ℓin (heightLength (1 - s₀) 0) qStar (multiIndexAbs k) ^ 2) *
            (twoRes G' G'ᴴ x y + twoRes G' G'ᴴ y x).re ≤
          θ * h ^ 2 * (g₀ j y).im) ∧
    -- hence the clauses of the stopping rule hold strictly at `s₀⁻`
    M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar H₀ g₀ s₀ H₀ qm

end QD.M8Init
