module

public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Proposition 13.3 (Spectral count at prescribed sites): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.Count

/-- **Proposition 13.3** (setting §13.1; proof Proposition 13.3).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed with (C3), the law is (H): a Brownian family `W` and `H = H^Λ_1 =
  hermitianBM S W 1`; `E ∈ I = [a, b] ⊂ (-2, 2)`; `G = G₁(E + iη) = matResolvent H (E + iη)`.
* Setting of the second estimate: a cube `Λ` containing the prescribed cube `Λ' = M8.countCube corner ε Θ` (distinguished
  corner, inward directions `εᵢeᵢ`, `εᵢ = ±1`); (13.4) (`M8.InCountRange M Θ C_η η`); the constants `c_tr, C_tr > 0`; "Fix
  `c_dens > 0` sufficiently small depending on `c_tr, C_tr` and then `c_loc > 0`": `∃ c_dens⁰, ∀ c_dens ≤ c_dens⁰, ∀ c_loc > 0`;
  the cells `M8.countCell` of side `k = ⌊Θ^{1/4}⌋` (indices below `⌊Θ^{1.05}/k⌋`), ordered adjacent pairs `M8.CellsAdjacent`,
  good pairs `M8.IsGoodPair`.
* "For sufficiently large `M, Θ`": `∃ M₀ Θ₀` after all fixed parameters.
* "Assume ... that for each ordered adjacent pair the probability of failure of (13.6) is at most `Θ^{-10}`":
  `P(¬ IsGoodPair ...) ≤ Θ^{-10}` for every ordered adjacent pair of cells of `Λ'`.
* "Fix an integer `k_* ≥ 1`, `ν_*, D > 0` and an integer `w₀ > 100(k_*+2)²`" (before `M₀, Θ₀`). "Prescribe `k_*+1` sites `𝒜`
  in the corner cube of side `w₀`, on distinct lines parallel to one axis, each with `k_*+1` consecutive sites in this cube
  starting at its site of `𝒜` and running inward": `M8.IsPrescribedSites corner ε w₀ k_* 𝒜`.
* "outside an event of probability at most `e^{-DΘ}`, (13.5) implies `λ_{k_*M}([Im G]_{𝒜𝒜}) ≥ e^{-ν_*Θ}`":
  `P(StartEstimate ∧ ¬count) ≤ e^{-DΘ}`, with `M8.StartEstimate c_tr C_tr Θ E η Λ' H`. The `r`-th largest eigenvalue of the
  Hermitian compression is at least `t` iff there is an isometry `V` from `ℂ^r` into the orbitals of `𝒜` with `V^*(Im G)V ⪰ t`
  (min-max); this form is used (`r = k_*M`), avoiding an ordering of eigenvalues.

Uses: `l.M9.*` (§14, the count at prescribed sites), Theorem 3.3.

Not vacuous: for `D` large the bound is a nontrivial restriction.

Words of the proof: Lemma 13.14 with `D + 1`; principal minors; lattice paths and cubes `Ω_*`; vertex-disjoint paths
(Proposition 9.4); `ς` bounds (9.2), Proposition 9.3, interlacing; Proposition 9.9; union bounds. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ ctr Ctr : ℝ, 0 < ctr → 0 < Ctr →
  ∃ cdens₀ : ℝ, 0 < cdens₀ ∧ ∀ cdens : ℝ, 0 < cdens → cdens ≤ cdens₀ → ∀ cloc : ℝ, 0 < cloc →
  ∀ Cη : ℝ, 0 < Cη →
  ∀ kStar : ℕ, 1 ≤ kStar → ∀ νstar D : ℝ, 0 < νstar → 0 < D → ∀ w₀ : ℕ, 100 * (kStar + 2) ^ 2 < w₀ →
  ∃ M₀ Θ₀ : ℝ,
  ∀ M : ℕ, M₀ ≤ M → ∀ Θ : ℝ, Θ₀ ≤ Θ → ∀ η : ℝ, M8.InCountRange M Θ Cη η →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ (corner ε : Fin 3 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) → M8.countCube corner ε Θ ⊆ Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let S := walkMatrix c Λ
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W 1 ω
    let G : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => matResolvent (H ω) ((E : ℂ) + Complex.I * (η : ℂ))
    let Λ' := M8.countCube corner ε Θ
    let k := M8.cellSide Θ
    let ncell := ⌊Θ ^ (1.05 : ℝ) / (k : ℝ)⌋₊
    let cell : (Fin 3 → ℕ) → Finset (Fin 3 → ℤ) := fun m => M8.countCell corner ε Θ m
    let IsCellIdx : (Fin 3 → ℕ) → Prop := fun m => ∀ i, m i < ncell
    -- the local estimate fails with probability at most `Θ^{-10}` for each ordered adjacent pair
    (∀ m m' : Fin 3 → ℕ, IsCellIdx m → IsCellIdx m' → M8.CellsAdjacent m m' →
      P {ω | ¬ M8.IsGoodPair cdens cloc E k Λ (cell m) (cell m') (H ω)} ≤ ENNReal.ofReal (Θ ^ (-10 : ℝ))) →
  ∀ 𝒜 : Finset (Fin 3 → ℤ), M8.IsPrescribedSites corner ε w₀ kStar 𝒜 →
    P {ω | M8.StartEstimate ctr Ctr Θ E η Λ' (H ω) ∧
        ¬ ∃ V : Matrix (Λ × Fin M) (Fin (kStar * M)) ℂ, orbProjSet M 𝒜 * V = V ∧ Vᴴ * V = 1 ∧
          Matrix.PosSemidef (Vᴴ * matImPart (G ω) * V - ((Real.exp (-(νstar * Θ)) : ℝ) : ℂ) • 1)} ≤
      ENNReal.ofReal (Real.exp (-(D * Θ)))

end QD.Count
