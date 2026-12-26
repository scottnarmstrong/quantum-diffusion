module

public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Lemma 13.14 (the count in the corner cube): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Corner

/-- **Lemma 13.14** (proof Proposition 13.3).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed with (C3), the law is (H): a Brownian family `W` and `H = H^Λ_1 =
  hermitianBM S W 1`; `E ∈ I = [a, b] ⊂ (-2, 2)`; `G = G₁(E + iη) = matResolvent H (E + iη)`.
* Setting of the second estimate (§13.1): a cube `Λ` containing the prescribed cube `Λ' = M8.countCube corner ε Θ` (distinguished
  corner, inward directions `εᵢeᵢ`, `εᵢ = ±1`); (13.4) (`M8.InCountRange M Θ C_η η`); the constants `c_tr, C_tr > 0`; "Fix
  `c_dens > 0` sufficiently small depending on `c_tr, C_tr` and then `c_loc > 0`": `∃ c_dens⁰, ∀ c_dens ≤ c_dens⁰, ∀ c_loc > 0`;
  the cells `M8.countCell` of side `k = ⌊Θ^{1/4}⌋` (indices below `⌊Θ^{1.05}/k⌋`), ordered adjacent pairs `M8.CellsAdjacent`,
  good pairs `M8.IsGoodPair`.
* "For sufficiently large `M, Θ`": `∃ M₀ Θ₀` after all fixed parameters.
* "Under the assumptions of Proposition 13.3": the setting, the range and the local failure bound of `QD.Count.Stmt` (the
  prescribed sites play no role here).
* "Assume ... that for each ordered adjacent pair the probability of failure of (13.6) is at most `Θ^{-10}`":
  `P(¬ IsGoodPair ...) ≤ Θ^{-10}` for every ordered adjacent pair of cells of `Λ'`.
* `D > 0` fixed before `M₀, Θ₀`; "for every prescribed integer `1 ≤ m ≤ Θ^{0.003}`": quantified after `Θ`.
* "outside probability `e^{-DΘ}`, (13.5) implies `λ_m([Im G]_{Λ'₀Λ'₀}) ≥ e^{-Θ^{0.98}}`": as in Proposition 13.3, the min-max
  form with an isometry into the orbitals of the corner subcube `Λ'₀ = M8.cornerSubcube corner ε Θ`.

Uses: Proposition 13.3 (step 1, with `D + 1`).

Not vacuous: as Proposition 13.3.

Words of the proof: maximal minor of the isometry `M8MaxminorClaim`; clipping Lemma 9.12; Gaussian auxiliary rows; Haar
rotations; Lemma 13.13; union over lists. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ ctr Ctr : ℝ, 0 < ctr → 0 < Ctr →
  ∃ cdens₀ : ℝ, 0 < cdens₀ ∧ ∀ cdens : ℝ, 0 < cdens → cdens ≤ cdens₀ → ∀ cloc : ℝ, 0 < cloc →
  ∀ Cη : ℝ, 0 < Cη →
  ∀ D : ℝ, 0 < D →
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
  ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ ^ (0.003 : ℝ) →
    P {ω | M8.StartEstimate ctr Ctr Θ E η Λ' (H ω) ∧
        ¬ ∃ V : Matrix (Λ × Fin M) (Fin m) ℂ, orbProjSet M (M8.cornerSubcube corner ε Θ) * V = V ∧ Vᴴ * V = 1 ∧
          Matrix.PosSemidef (Vᴴ * matImPart (G ω) * V - ((Real.exp (-(Θ ^ (0.98 : ℝ))) : ℝ) : ℂ) • 1)} ≤
      ENNReal.ofReal (Real.exp (-(D * Θ)))

end QD.M8Corner
