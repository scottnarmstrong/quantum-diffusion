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
# Claim `M8BasicClaim` (the bounds before stopping): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8BasicClaim

/-- **Claim `M8BasicClaim`**, §13.2 ("Before stopping, ...").

"Before stopping, (8.3) follows from the initial bounds and `log(n+M) ≤ R`. The block change gives `‖(G_s)_{xy}‖ ≤ R²` and
`R^{-2} ≤ Im g_x ≤ R²`. Since `|msc(z_j)|^{-2} - 1 = η_j/Im msc(z_j) ≥ η_j`, we have `‖K⁺_s‖ ≤ h²`. Thus the distances imply
(8.9) and `‖X⁺_s - K⁺_s‖ ≤ μh²`. The walk estimate (5.12) gives `‖K⁺_s‖_{1→2} ≤ C√h`."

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
* "Before stopping": per-time reading as in `QD.M8Weight.Stmt`: the initial input `H₀` with `M8.InitialEstimate` and its upper
  solutions `g₀`; a time `t ∈ [s₀, s_fin]` and a time-side whose input `H` is Hermitian and satisfies the clauses of the stopping
  rule strictly (`M8.StopClausesAt … t H q_max`, any `q_max`); `g` the upper solution of `H` at `z_j`, `G = G_t(z_j)`,
  `G₀ = G_{s₀}(z_j)`, `h = h_j(t)`, `m = msc(z_j)`, `K⁺_t = walkKernel S t m m̄`.
* "(8.3) follows": `M4.BasicBounds n ℓ_in R h G₀ G` (`L = ℓ_in`, `log(n+M) ≤ R`, `h ≥ ℓ_in/2`, the diagonal bounds at `s₀`
  and `‖G_{xx} - (G_{s₀})_{xx}‖ ≤ R^{-2}/10`).
* "The block change gives `‖G_{xy}‖ ≤ R²` and `R^{-2} ≤ Im g_x ≤ R²` ... the distances imply (8.9) and `‖X⁺ - K⁺‖ ≤ μh²`":
  `M4.EvolutionCore S t η_j m n R μ G g` (blocks `≤ R²`, `R^{-2} ≤ Im g ≤ R²`, `‖X⁺‖ ≤ 4h²`, `‖X⁺⁺ - K⁺⁺‖ ≤ μh²`, `h ≤ n`,
  `‖X⁺ - K⁺‖ ≤ μh²`): the conditions of the evolution with `ε₂ = μ` (the paper's `μ < ε₂/2`).
* "`‖K⁺_s‖ ≤ h²`": `matOpNorm K⁺ ≤ h²`; "`‖K⁺_s‖_{1→2} ≤ C√h`": `normOneTwo K⁺ ≤ C_w √h` with `∃ C_w` (depending on `I, c_*`;
  quantified before `M₀`).
* The rest of the paragraph (Proposition 8.8 gives (8.7); Lemma 8.16) applies other nodes and is not restated.

Uses: Lemma 13.5, Lemma 13.7, Lemma 13.8, Lemma 13.9, Lemma 13.10 (the size and displacement hypotheses for
(8.12)), `M8PersistClaim` ((8.3), (8.9) up to the exit).

Not vacuous: at `s₀` with `H = H₀` and Lemma 13.4.

Words of the proof: crude bounds of Definition 13.1; the block change `< ℓ_in^{-0.01}`; `|msc|^{-2} = 1 + η/Im msc`; the walk
estimate (5.12). -/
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
  ∃ Cw : ℝ, 0 < Cw ∧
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
    let R := M8.radius ℓin
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
    let jfin := M8.jFin ℓ ℓin
    ∀ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₀.IsHermitian → IsRangeOne H₀ →
      M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀ →
    ∀ g₀ : ℕ → Λ → ℂ, (∀ j, j ≤ jfin → IsUpperSolution H₀ S s₀ (M8.param E ℓ j) (g₀ j)) →
    ∀ t : ℝ, s₀ ≤ t → t ≤ sFin → ∀ qm : ℕ,
    ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar H₀ g₀ t H qm →
    ∀ j, j ≤ jfin → ∀ g : Λ → ℂ, IsUpperSolution H S t (M8.param E ℓ j) g →
      let z := M8.param E ℓ j
      let m := scStieltjes z
      let G := shiftedResolvent H S t z g
      let G₀ := shiftedResolvent H₀ S s₀ z (g₀ j)
      let h := heightLength (1 - t) (M8.eta ℓ j)
      let Kp := walkKernel S t m (conj m)
      M4.BasicBounds (M8.sideLength ℓ) ℓin R h G₀ G ∧
      M4.EvolutionCore S t (M8.eta ℓ j) m (M8.sideLength ℓ) R μ G g ∧
      matOpNorm Kp ≤ h ^ 2 ∧ normOneTwo Kp ≤ Cw * Real.sqrt h

end QD.M8BasicClaim
