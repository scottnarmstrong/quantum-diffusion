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
# Lemma 13.5 (bounds through the weight): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Weight

/-- **Lemma 13.5** (setting §13.3 ).

"At every retained order, for `G^{(k')}` evaluated at `z_j`, we have `‖G^{(k')}Ψ₋^{-1/2}‖ ≤ h_j`, `‖Ψ₋^{-1/2}G^{(k')}‖ ≤ h_j`,
`‖Ψ₋^{-1/2}G^{(k')}Ψ₋^{-1/2}‖ ≤ ℓ_in²`, `‖P_xG^{(k')}Ψ₋^{-1/2}‖ + ‖Ψ₋^{-1/2}G^{(k')}P_x‖ ≤ ℓ_in⁹`. At order zero these bounds hold
also with `Ψ_j` in place of `Ψ₋`."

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
* "one reached insertion": a correction time `t = s'` (`M8.IsCorrectionTime`) in `[s₀, s_fin]`, the data at `s'⁻` with
  `q_max = q_* + 3·#{corrections at or after s'}` (the imminent one counted, §13.2); the common `h̃ = (1 - s')^{-1/2}` and the
  denominators `γ = M3.jumpDenominators ℓ_in h̃ q_*` of (7.16) (`γ₀ = 1`, so `G^{(0)} = G`).
* `G^{(k')} = orbDisplaceNorm γ k' G` ((8.1)); "retained" orders: `|k'| ≤ q_max - 3` (`M8.ordersUpTo (q_max - 3)`);
  `Ψ₋ = M8.weightRetained`, `Ψ_j = M8.weightFrom j` ((13.11)); `Ψ^{-1/2} = cfc (t ↦ (√t)⁻¹) Ψ` (the matrices are Hermitian
  with `Ψ ⪰ ℓ_in^{12}`, so this is the paper's inverse square root). `P_x = siteProj M x`.
* "for large `ℓ_in`": `∃ M₀`.

Uses: Lemma 13.7 (Step 1: interior resolvents `≤ ℓ_in²`, ends `≤ h_j`, restricted ends `≤ ℓ_in⁹`), Lemma 13.10 (Step 2, with
`Ψ_j`).

Not vacuous: at `s₀` with `H = H₀` (Lemma 13.4 gives the clauses).

Words of the proof: retain one summand; telescoping in `j`; (6.13); Lemma 8.16; (8.7); `‖P_xΨ₋^{1/2}‖² ≤ ℓ_in^{13}`. -/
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
    let Ψj : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun j => M8.weightFrom j jfin ℓin γ hj G
    let isq : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun A => cfc (fun x : ℝ => (Real.sqrt x)⁻¹) A
    ∀ j, j ≤ jfin →
      (∀ k ∈ M8.ordersUpTo (qm - 3),
        matOpNorm (orbDisplaceNorm γ k (G j) * isq (Ψm)) ≤ hj j ∧ matOpNorm (isq (Ψm) * orbDisplaceNorm γ k (G j)) ≤ hj j ∧
        matOpNorm (isq (Ψm) * orbDisplaceNorm γ k (G j) * isq (Ψm)) ≤ ℓin ^ (2 : ℕ) ∧
        ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k (G j) * isq (Ψm)) + matOpNorm (isq (Ψm) * orbDisplaceNorm γ k (G j) * siteProj M x) ≤ ℓin ^ (9 : ℕ)) ∧
      -- at order zero also with `Ψ_j`
      matOpNorm (orbDisplaceNorm γ 0 (G j) * isq (Ψj j)) ≤ hj j ∧ matOpNorm (isq (Ψj j) * orbDisplaceNorm γ 0 (G j)) ≤ hj j ∧
        matOpNorm (isq (Ψj j) * orbDisplaceNorm γ 0 (G j) * isq (Ψj j)) ≤ ℓin ^ (2 : ℕ) ∧
        ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ 0 (G j) * isq (Ψj j)) + matOpNorm (isq (Ψj j) * orbDisplaceNorm γ 0 (G j) * siteProj M x) ≤ ℓin ^ (9 : ℕ)

end QD.M8Weight
