module

public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Lemma 13.11 (minors of the resolvent on good pairs): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Minors

/-- **Lemma 13.11**.

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed with (C3), the law is (H): a Brownian family `W` and `H = H^Λ_1 =
  hermitianBM S W 1`; `E ∈ I = [a, b] ⊂ (-2, 2)`; `G = G₁(E + iη) = matResolvent H (E + iη)`.
* Setting of the second estimate (§13.1): a cube `Λ` containing the prescribed cube `Λ' = M8.countCube corner ε Θ` (distinguished
  corner, inward directions `εᵢeᵢ`, `εᵢ = ±1`); (13.4) (`M8.InCountRange M Θ C_η η`); the constants `c_tr, C_tr > 0`; "Fix
  `c_dens > 0` sufficiently small depending on `c_tr, C_tr` and then `c_loc > 0`": `∃ c_dens⁰, ∀ c_dens ≤ c_dens⁰, ∀ c_loc > 0`;
  the cells `M8.countCell` of side `k = ⌊Θ^{1/4}⌋` (indices below `⌊Θ^{1.05}/k⌋`), ordered adjacent pairs `M8.CellsAdjacent`,
  good pairs `M8.IsGoodPair`.
* "For sufficiently large `M, Θ`": `∃ M₀ Θ₀` after all fixed parameters.
* "Except on an event of probability at most `e^{-(D+5)Θ}`" (`D` of Proposition 13.3, quantified before `M₀, Θ₀`; `C_D` after `D`,
  the
  constant `C` of the last term before `D`).
* "take any `1 ≤ m ≤ m_cells` good ordered pairs with sets `Ω⁺` at mutual distance at least two, and subsets as in (13.6)":
  `m` ordered adjacent pairs of cells of `Λ'` (indices `(mⱼ, m'ⱼ)`), each `M8.IsGoodPair` for `H`, with the sets
  `Ω⁺ⱼ = M8.regionPlus (M8.pairRegion Λ Qⱼ Q'ⱼ k)` at graph distance at least two (distinct and not nearest neighbours), and subsets
  `Q₁ⱼ ⊆ Qⱼ`, `Q'₁ⱼ ⊆ Q'ⱼ` with at least `c_dens k³` sites.
* "There are coordinate sets `𝓔, 𝓔'` with `m_rows` coordinates from each of the first and second subsets": injective maps
  `e, e' : Fin m × Fin m_rows → Λ × Fin M` with `e(j, ·)` in the orbitals of `Q₁ⱼ` and `e'(j, ·)` in those of `Q'₁ⱼ`.
* (13.30): `log|det G_{𝓔𝓔'}| ≥ -C_D(Θ + mΘ^{0.28}) - C m m_rows log Θ`, written as
  `|det G_{𝓔𝓔'}| ≥ exp(...)` (no junk value of `log 0`; asserts the minor is nonzero).
* The local failure bound of Proposition 13.3 is not used by this lemma and is not assumed.

Uses: Lemma 13.13 (step 1).

Not vacuous: the event is a nontrivial restriction on `H`.

Words of the proof: shift of the imaginary part on `Ω₀`; Jacobi's identity; Proposition 9.5 (multiaffine polynomial, `0.99` moment);
Markov and union bound; Schur complement; singular values of isolated blocks; maximal minors and Cramer's rule. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ ctr Ctr : ℝ, 0 < ctr → 0 < Ctr →
  ∃ cdens₀ : ℝ, 0 < cdens₀ ∧ ∀ cdens : ℝ, 0 < cdens → cdens ≤ cdens₀ → ∀ cloc : ℝ, 0 < cloc →
  ∀ Cη : ℝ, 0 < Cη →
  ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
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
    let k := M8.cellSide Θ
    let ncell := ⌊Θ ^ (1.05 : ℝ) / (k : ℝ)⌋₊
    let cell : (Fin 3 → ℕ) → Finset (Fin 3 → ℤ) := fun m => M8.countCell corner ε Θ m
    let IsCellIdx : (Fin 3 → ℕ) → Prop := fun m => ∀ i, m i < ncell
    P {ω | ¬ ∀ m : ℕ, 1 ≤ m → m ≤ M8.mCells Θ →
        ∀ (pr : Fin m → (Fin 3 → ℕ) × (Fin 3 → ℕ)) (Q₁ Q₁' : Fin m → Finset (Fin 3 → ℤ)),
          (∀ j, IsCellIdx (pr j).1 ∧ IsCellIdx (pr j).2 ∧ M8.CellsAdjacent (pr j).1 (pr j).2 ∧
            M8.IsGoodPair cdens cloc E k Λ (cell (pr j).1) (cell (pr j).2) (H ω)) →
          (∀ j j', j ≠ j' →
            ∀ x ∈ M8.regionPlus (M8.pairRegion Λ (cell (pr j).1) (cell (pr j).2) k),
            ∀ y ∈ M8.regionPlus (M8.pairRegion Λ (cell (pr j').1) (cell (pr j').2) k),
              x ≠ y ∧ ¬ IsNNBond x.1 y.1) →
          (∀ j, Q₁ j ⊆ cell (pr j).1 ∧ Q₁' j ⊆ cell (pr j).2 ∧
            cdens * (k : ℝ) ^ 3 ≤ (Q₁ j).card ∧ cdens * (k : ℝ) ^ 3 ≤ (Q₁' j).card) →
          ∃ e e' : Fin m × Fin (M8.mRows Θ) → Λ × Fin M, Function.Injective e ∧ Function.Injective e' ∧
            (∀ j r, (e (j, r)).1.1 ∈ Q₁ j ∧ (e' (j, r)).1.1 ∈ Q₁' j) ∧
            Real.exp (-(CD * (Θ + m * Θ ^ (0.28 : ℝ))) - C * m * M8.mRows Θ * Real.log Θ) ≤
              ‖((G ω).submatrix e e').det‖} ≤
      ENNReal.ofReal (Real.exp (-((D + 5) * Θ)))

end QD.M8Minors
