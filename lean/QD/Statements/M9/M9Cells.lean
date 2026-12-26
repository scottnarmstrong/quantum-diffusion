module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M8.Setup
public import QD.Defs.M8.Count

/-!
# Lemma 14.5 (local estimates for pairs of cells): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Cells

/-- **Lemma 14.5** (setting §14.3; proof Lemma 14.5).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `j ≥ 1`, `IH(j)` (the proof applies Lemma 14.3, "the preceding estimates with `ℓ = k`"); prefix Σ, `∀ C_G`,
  `∃ D₀min ∀ D₀`, `∀ C_𝖺 C_𝖾`; `∀ C_cnt > 0`, `Θ = C_cnt log J`; the cube `Λ` of the count (side
  `n ∈ [J^{80}, 3J^{100}]`), `E ∈ I_j`, `E_* = Re QD.normalizedShift J E`; `k = ⌊Θ^{1/4}⌋` (`QD.M8.cellSide`).
* "For two adjacent cells `Q, Q'` of side `k` in the observation cube of Proposition 13.3": the observation cube
  `QD.M8.countCube c₀ ε Θ ⊆ Λ` with corner `c₀` and inward signs `ε`, cells `QD.M8.countCell c₀ ε Θ m`, `m'` with
  `QD.M8.CellsAdjacent m m'`, indices below `⌊Θ^{1.05}/k⌋` (the cells partitioning `Λ'`, §13.1; as in
  `QD.Count.Stmt`). "each prescribed ordered pair": deterministic `(m, m')`.
* "Suppose `M ≤ Θ^{0.001}`": hypothesis.
* "fixed `ρ_dens > 0`" and "`c`" (the constant of Lemma 9.13, depending on `ρ_dens`): `∀ ρ > 0 ∃ c > 0`, before `M₀`.
* (14.6) "for all `A' ⊂ Q'`, `A'' ⊂ Q` of cardinalities at least `ρ_dens k³`" with `G_Ω = ((H^Λ_1)_{ΩΩ} - E_* - ik^{-2})⁻¹`:
  `QD.M8.IsGoodPair ρ c E_* k Λ Q Q' H^Λ_1` (C3's packaging of both inequalities of (14.6), §13 (13.6)).
* "outside probability `Θ^{-10}`": `P {¬ IsGoodPair …} ≤ Θ^{-10}`.
* "The event depends only on the entries with both ends in `Ω⁺`": for all `ω, ω'` whose matrices `H^Λ_1` agree on the blocks
  with both sites in `Ω⁺ = QD.M8.regionPlus Ω`, the event holds at `ω` iff at `ω'`.

Not vacuous: as `QD.Induction.Stmt`; `M ≤ Θ^{0.001}` holds for large `J` at fixed `M`.

Uses: Proposition 14.1/`M9CountstepClaim` (first case, the local hypothesis of Proposition 13.3 for each ordered pair). Words of
the proof:
auxiliary cube of side `⌈k^{100}⌉`; Lemma 14.3 at `ℓ = k`; `‖X⁺_aux - ((Id - S_aux) + k^{-2}v_*^{-1})⁻¹‖ ≤ εk²`; profile at
order `30000`; Gaussian net bound on `(H^Λ_1)_{Ω,Ω⁺∖Ω}`; Lemma 9.13. -/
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
  ∀ Ccnt : ℝ, 0 < Ccnt →
  ∀ ρ : ℝ, 0 < ρ → ∃ cloc : ℝ, 0 < cloc ∧
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
    let J := lengthJ M p.B j
    let Θ := countTheta Ccnt J
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → J ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ 3 * J ^ (100 : ℝ) →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    (M : ℝ) ≤ Θ ^ (0.001 : ℝ) →
  ∀ c₀ ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube c₀ ε Θ ⊆ Λ →
  ∀ m m' : Fin 3 → ℕ, (∀ i, m i < ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) →
    (∀ i, m' i < ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) → M8.CellsAdjacent m m' →
    let k := M8.cellSide Θ
    let Q := M8.countCell c₀ ε Θ m
    let Q' := M8.countCell c₀ ε Θ m'
    let Es := (normalizedShift J E).re
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM (walkMatrix c Λ) W 1 ω
    P {ω | ¬ M8.IsGoodPair ρ cloc Es k Λ Q Q' (H ω)} ≤ ENNReal.ofReal (Θ ^ (-10 : ℝ)) ∧
    ∀ ω ω' : Ω,
      (∀ x y : Λ, x ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) → y ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k) →
        block (H ω) x y = block (H ω') x y) →
      (M8.IsGoodPair ρ cloc Es k Λ Q Q' (H ω) ↔ M8.IsGoodPair ρ cloc Es k Λ Q Q' (H ω'))

end QD.M9Cells
