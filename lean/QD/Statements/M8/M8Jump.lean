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
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 13.7 (Change at a correction): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Jump

/-- **Lemma 13.7** (Change at a correction).

"On the segment of inputs obtained by adding `uỸ'` for `0 ≤ u ≤ 1`, let `∂` denote either the change from `u = 0` or the derivative
at `u` in the direction of a subsum `Y''`. For all retained orders, at each `z_j`, `‖∂G^{(k')}‖ ≤ ℓ_in^{-1000}h_j²`,
`‖P_x∂G^{(k')}P_y‖ ≤ ℓ_in^{-1000}`, `‖P_x∂G^{(k')}‖ + ‖∂G^{(k')}P_x‖ ≤ ℓ_in^{-1000}h_j`, `‖Ψ_j^{-1/2}(∂G)Ψ_j^{-1/2}‖ ≤ ℓ_in^{-1000}`."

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
* The insertion at the correction time `t = s'` and the admissible construction of `Ỹ'` exactly as in `QD.M8Insert.Stmt` (every
  admissible choice of boxes; `Y'` Hermitian of range one; "All weights in the proof have their values before the correction":
  `Ψ₋`, `Ψ_j`, `γ`, `q_max` at `s'⁻`).
* "On the segment of inputs obtained by adding `uỸ'` for `0 ≤ u ≤ 1`": the inputs `H + uỸ'`; their shifted resolvents at `z_j`
  with any upper solution (it exists for the Hermitian input and is unique, Proposition 5.1; the proof identifies it).
* "`∂` either the change from `u = 0` or the derivative at `u` in the direction of a subsum `Y''`": (change) `G(u) - G(0)`;
  (derivative) for every subsum `Y'' = ∑_{i∈T} partᵢ` and the upper solutions along `ε ↦ H + uỸ' + εY''`, the derivative at
  `ε = 0` exists (`HasDerivAt` of the entries, `Matrix.of.symm`) and is the `∂G` bounded. The displaced change is the
  change of the displaced matrices (`orbDisplaceNorm` is linear).
* The four bounds at every retained order `|k'| ≤ q_max - 3` and `j ≤ j_fin`; the last at order zero (`∂G` itself) with
  `Ψ_j^{-1/2} = cfc (t ↦ (√t)⁻¹) Ψ_j`.

Uses: `M8XjumpClaim`, the jumps of the tests in (P3) (§13.3), Lemma 13.8 (Steps 1-2), Lemma 13.10 (Step 2),
`M8O11Claim` (exiting jump).

Not vacuous: `Y' = 0` (then `Ỹ' = 0` and `∂ = 0`).

Words of the proof: Step 1: `G(u, w)` with `Y(u, w) = uỸ' - τ diag(Sw)`, (13.12), (13.15), Neumann series, (6.13),
Lemma 8.16, (13.13); Step 2: `𝓘 = (1 - τX⁺⁺S)⁻¹` (norm `≤ 2`, row sums `≤ CR^{10}` by Lemma 5.4), contraction for the
trace, identification by Proposition 5.1. -/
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
    let Ψj : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun j => M8.weightFrom j jfin ℓin γ hj G
    let isq : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun A => cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A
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
    let z : ℕ → ℂ := fun j => M8.param E ℓ j
    let Hu : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => H + (u : ℂ) • Yt
    let Ysub : Finset (Fin N) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun T => ∑ i ∈ T, part i
    ∀ j, j ≤ jfin → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      -- `∂` the change from `u = 0`
      (∀ gu : Λ → ℂ, IsUpperSolution (Hu u) S t (z j) gu →
        let dG := shiftedResolvent (Hu u) S t (z j) gu - G j
        (∀ k ∈ M8.ordersUpTo (qm - 3),
          matOpNorm (orbDisplaceNorm γ k dG) ≤ ℓin ^ (-1000 : ℝ) * hj j ^ 2 ∧
          (∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k dG * siteProj M y) ≤ ℓin ^ (-1000 : ℝ)) ∧
          ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k dG) + matOpNorm (orbDisplaceNorm γ k dG * siteProj M x) ≤ ℓin ^ (-1000 : ℝ) * hj j) ∧
        matOpNorm (isq (Ψj j) * dG * isq (Ψj j)) ≤ ℓin ^ (-1000 : ℝ)) ∧
      -- `∂` the derivative at `u` in the direction of a subsum
      (∀ T : Finset (Fin N), ∀ gc : ℝ → Λ → ℂ,
        (∀ ε : ℝ, IsUpperSolution (Hu u + (ε : ℂ) • Ysub T) S t (z j) (gc ε)) →
        ∃ dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
          HasDerivAt (fun ε : ℝ => Matrix.of.symm (shiftedResolvent (Hu u + (ε : ℂ) • Ysub T) S t (z j) (gc ε)))
            (Matrix.of.symm dG) 0 ∧
          (∀ k ∈ M8.ordersUpTo (qm - 3),
            matOpNorm (orbDisplaceNorm γ k dG) ≤ ℓin ^ (-1000 : ℝ) * hj j ^ 2 ∧
          (∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k dG * siteProj M y) ≤ ℓin ^ (-1000 : ℝ)) ∧
          ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k dG) + matOpNorm (orbDisplaceNorm γ k dG * siteProj M x) ≤ ℓin ^ (-1000 : ℝ) * hj j) ∧
          matOpNorm (isq (Ψj j) * dG * isq (Ψj j)) ≤ ℓin ^ (-1000 : ℝ))

end QD.M8Jump
