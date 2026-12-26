module

public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Lemma 13.13 (transport of the row size to the corner): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Transport

/-- **Lemma 13.13** (definitions; proof Lemma 13.14).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed with (C3), the law is (H): a Brownian family `W` and `H = H^Λ_1 =
  hermitianBM S W 1`; `E ∈ I = [a, b] ⊂ (-2, 2)`; `G = G₁(E + iη) = matResolvent H (E + iη)`.
* Setting of the second estimate (§13.1): a cube `Λ` containing the prescribed cube `Λ' = M8.countCube corner ε Θ` (distinguished
  corner, inward directions `εᵢeᵢ`, `εᵢ = ±1`); (13.4) (`M8.InCountRange M Θ C_η η`); the constants `c_tr, C_tr > 0`; "Fix
  `c_dens > 0` sufficiently small depending on `c_tr, C_tr` and then `c_loc > 0`": `∃ c_dens⁰, ∀ c_dens ≤ c_dens⁰, ∀ c_loc > 0`;
  the cells `M8.countCell` of side `k = ⌊Θ^{1/4}⌋` (indices below `⌊Θ^{1.05}/k⌋`), ordered adjacent pairs `M8.CellsAdjacent`,
  good pairs `M8.IsGoodPair`.
* "For sufficiently large `M, Θ`": `∃ M₀ Θ₀` after all fixed parameters.
* "Assume ... that for each ordered adjacent pair the probability of failure of (13.6) is at most `Θ^{-10}`":
  `P(¬ IsGoodPair ...) ≤ Θ^{-10}` for every ordered adjacent pair of cells of `Λ'`. (used in step 2 of the proof: "Each event (13.6) ...")
* "`c_many = min(1/16, c_tr²/(32C_tr))`, `0 < c_dens < c_many/8`": `M8.cMany`; the bound on `c_dens` is part of "sufficiently
  small" (`c_dens⁰`), asserted here as a hypothesis `c_dens < c_many/8` as well.
* `c_cut`, `p`, the rows `A` as in Lemma 13.12. "For the fixed auxiliary rows, outside probability `3e^{-(D+5)Θ}`, the following
  holds for all the lists in Lemma 13.12": the lists `𝓔₀` of `p` distinct coordinates at sites of `Λ'₀`, where
  `Φ'_{·𝓔₀}` is invertible.
* "Suppose `‖w_x‖ ≤ c_cut^{-1}` throughout `Λ'` and, away from pivot sites, (13.35)" (`M8.siteRowNorm`, `M8.IsBalanced`).
  "If at least `c_many|Λ'|` sites away from pivot sites have `u_x ≥ -10 log Θ`" (`u_x = M8.logRowSize`), "then
  `max_{x∈Λ'₀} u_x ≥ -10 log Θ - C_DΘ^{0.95}`": some site of `Λ'₀` attains the bound.

Uses: Lemma 13.14 (step 3).

Not vacuous: the event is a nontrivial restriction on `H`.

Words of the proof: (13.36) from Lemma 13.11, Lemma 13.12 and interlacing for rank-`p` changes; independence of the local
events on disjoint `Ω⁺`; translation of a subcube to `Λ'₀` and averaging of quantiles. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ ctr Ctr : ℝ, 0 < ctr → 0 < Ctr →
  ∃ cdens₀ : ℝ, 0 < cdens₀ ∧ ∀ cdens : ℝ, 0 < cdens → cdens ≤ cdens₀ → ∀ cloc : ℝ, 0 < cloc →
  ∀ Cη : ℝ, 0 < Cη →
  ∀ D : ℝ, 0 < D → ∀ Ccut : ℝ, 10 + 2 * Cη < Ccut →
  ∃ CD : ℝ, 0 < CD ∧ ∃ M₀ Θ₀ : ℝ,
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
    cdens < M8.cMany ctr Ctr / 8 →
  ∀ p : ℕ, (p : ℝ) < Θ ^ (0.003 : ℝ) → ∀ A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ,
    let ccut := M8.cCut Ccut Θ
    P {ω | ∃ (𝓔₀ : Fin p → Λ × Fin M), Function.Injective 𝓔₀ ∧ (∀ i, (𝓔₀ i).1.1 ∈ M8.cornerSubcube corner ε Θ) ∧
        IsUnit ((((A * (((Real.sqrt η : ℝ) : ℂ) • G ω)).submatrix Fin.castSucc id)).submatrix id 𝓔₀) ∧
        let w := M8.interpRow η (G ω) A 𝓔₀
        (∀ x : Λ, x.1 ∈ Λ' → M8.siteRowNorm w x ≤ ccut⁻¹) ∧ M8.IsBalanced Θ Λ' w 𝓔₀ ∧
        M8.cMany ctr Ctr * (Λ'.card : ℝ) ≤
          ((Finset.univ.filter fun x : Λ => x.1 ∈ Λ' ∧ x ∉ M8.pivotSites 𝓔₀ ∧
            -(10 * Real.log Θ) ≤ M8.logRowSize ccut w x).card : ℝ) ∧
        ¬ ∃ x : Λ, x.1 ∈ M8.cornerSubcube corner ε Θ ∧
          -(10 * Real.log Θ) - CD * Θ ^ (0.95 : ℝ) ≤ M8.logRowSize ccut w x} ≤
      ENNReal.ofReal (3 * Real.exp (-((D + 5) * Θ)))

end QD.M8Transport
