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
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lemma 13.6 (Truncation of the drift integral): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Insert

/-- **Lemma 13.6** (Truncation of the drift integral).

"There is a choice of `Ỹ'` which is a sum of Hermitian matrices supported in boxes of side lengths comparable to `h̃`. For every
subsum `Y''` and every retained order, `‖Ψ₋^{1/2}(Y'')^{(k')}Ψ₋^{1/2}‖ ≤ ℓ_in^{-9800}`, `rank(Y' - Ỹ') ≤ ℓ_in^{20040}M h̃²‖Y'‖²_HS`."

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
* Per-time reading of "at one reached insertion, using only the data just before it" (§13.3): the initial input `H₀ = Ĥ_{s₀}`
  (Hermitian, range one) satisfies the initial estimate `M8.InitialEstimate` with `μ₀`, and `g₀ j` is its upper solution at `z_j`
  (the initial data `G_{s₀}, g_{s₀}`, §13.2); the input `H` at the time-side considered is Hermitian and the clauses (i)-(iii)
  of the stopping rule hold strictly there (`M8.StopClausesAt … H₀ g₀ t H q_max`), which is what "reached" gives at that side;
  `G j` is the shifted resolvent of `H` at `z_j` with an upper solution `gs j` (unique by Proposition 5.1). Nothing else about the
  history of the path enters the proofs, so the statement is for every such `H`.
* The insertion at the correction time `t = s'` as in `QD.M8Weight.Stmt` (data at `s'⁻`, `q_max` with the imminent correction,
  `h̃`, `γ`, `Ψ₋`); `Y'` (the drift integral since the preceding correction) is Hermitian of range one ((13.8)).
* "There is a choice of `Ỹ'`": stated for every admissible choice, i.e. every
  partition `B`, assignment and corners with `M8.IsInsertionBoxes Λ c₁ C₁ h̃ B assign xQ`, and `Ỹ'` the construction
  `M8.truncatedCorrection ℓ_in q_max γ Ψ̂ B assign xQ Y'` with `Ψ̂ = M8.fejerAverage h̃ Ψ` (`Ψ = M8.weightFull`). This is the
  `Ỹ'` that `M8.IsCorrectionRule` inserts, whatever choice it makes, and it is true by the paper's proof (which works for any
  partition comparable to `h̃`). It is stronger than "there is a choice".
* "a sum of Hermitian matrices supported in boxes": `Ỹ' = ∑ᵢ partᵢ`, with `partᵢ` the embedded truncated part of box `i`, Hermitian
  and supported on the
  orbitals of the enlarged box `Qᵢ = M8.layerEnlarge Λ (Bᵢ)` (`P_Q partᵢ P_Q = partᵢ`), whose sides are between `c₁h̃` and
  `C₁h̃ + 2`.
* "For every subsum `Y''`": `Y'' = ∑_{i ∈ T} partᵢ` for every set `T` of boxes; "every retained order": `|k'| ≤ q_max - 3`;
  `(Y'')^{(k')} = orbDisplaceNorm γ k' Y''`; `Ψ₋^{1/2} = cfc √ Ψ₋`.
* The rank bound: `Matrix.rank (Y' - Ỹ') ≤ ℓ_in^{20040} M h̃² ‖Y'‖²_HS` (`hsNorm`).

Uses: `M8RankClaim` (with (13.9)), Lemma 13.7 (Step 1), Lemma 13.8 (Step 2, group derivatives).

Not vacuous: `Y' = 0` gives `Ỹ' = 0`; admissible boxes exist for `c₁ ≤ 1/2`, `C₁ ≥ 3`.

Words of the proof: (6.13) about `x_Q`; outer factors `Ψ̂^{1/2}ι_Q𝒮_{Q,k''}Ψ_Q^{-1/2}` of norm `≤ 1`; colouring of the boxes;
range of `Ψ̂`; Lemma 8.16; (13.14); discarded rank `≤ ℓ_in^{20000}∑_Q‖Ψ_Q^{1/2}Y'_QΨ_Q^{1/2}‖²_HS`; seven shifts;
Schur's test. -/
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
    ∀ H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₀.IsHermitian → IsRangeOne H₀ →
      M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H₀ →
    ∀ g₀ : ℕ → Λ → ℂ, (∀ j, j ≤ jfin → IsUpperSolution H₀ S s₀ (M8.param E ℓ j) (g₀ j)) →
    ∀ t : ℝ, M8.IsCorrectionTime ℓ ℓin t → s₀ ≤ t → t ≤ sFin →
    let qm := M8.qMax qStar (M8.correctionsFrom ℓ ℓin t)
    ∀ H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H.IsHermitian →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qStar H₀ g₀ t H qm →
    ∀ (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gs : ℕ → Λ → ℂ),
      (∀ j, j ≤ jfin → IsUpperSolution H S t (M8.param E ℓ j) (gs j) ∧
        G j = shiftedResolvent H S t (M8.param E ℓ j) (gs j)) →
    let hT := heightLength (1 - t) 0
    let γ := M3.jumpDenominators ℓin hT qStar
    let hj : ℕ → ℝ := fun j => heightLength (1 - t) (M8.eta ℓ j)
    let Ψm := M8.weightRetained jfin qm ℓin γ hj G
    ∀ Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y'.IsHermitian → IsRangeOne Y' →
    ∀ (N : ℕ) (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
      M8.IsInsertionBoxes Λ c₁ C₁ hT B assign xQ →
    let Ψhat := M8.fejerAverage hT (M8.weightFull jfin qm ℓin γ hj G)
    let part : Fin N → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
      M8.boxEmbed (M8.layerEnlarge Λ (B i))
        (M8.truncatedBoxPart (ℓin ^ (-10000 : ℝ)) (M8.boxWeight (M8.layerEnlarge Λ (B i)) (xQ i) γ qm Ψhat)
          (M8.boxRestrict (M8.layerEnlarge Λ (B i))
            (∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y' r)))
    let Yt := M8.truncatedCorrection ℓin qm γ Ψhat B assign xQ Y'
    -- a sum of Hermitian matrices supported in the enlarged boxes
    Yt = ∑ i, part i ∧
    (∀ i, (part i).IsHermitian ∧
      orbProjSet M (M8.layerEnlarge Λ (B i)) * part i * orbProjSet M (M8.layerEnlarge Λ (B i)) = part i) ∧
    -- (13.15): every subsum, every retained order
    (∀ T : Finset (Fin N), ∀ k ∈ M8.ordersUpTo (qm - 3),
      matOpNorm (cfc Real.sqrt Ψm * orbDisplaceNorm γ k (∑ i ∈ T, part i) * cfc Real.sqrt Ψm) ≤ ℓin ^ (-9800 : ℝ)) ∧
    ((Y' - Yt).rank : ℝ) ≤ ℓin ^ (20040 : ℝ) * M * hT ^ 2 * hsNorm Y' ^ 2

end QD.M8Insert
