module

public import QD.Defs.M8.Count
public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Lemma 13.12 (the diagonal Jacobian): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M8Jacobian

/-- **Lemma 13.12** (definitions proof of Lemma 13.11, §13.7; proof Lemma 13.12, §13.8).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting of §13: the field is fixed with (C3), the law is (H): a Brownian family `W` and `H = H^Λ_1 =
  hermitianBM S W 1`; `E ∈ I = [a, b] ⊂ (-2, 2)`; `G = G₁(E + iη) = matResolvent H (E + iη)`.
* Setting of the second estimate (§13.1): a cube `Λ` containing the prescribed cube `Λ' = M8.countCube corner ε Θ` (distinguished
  corner, inward directions `εᵢeᵢ`, `εᵢ = ±1`); (13.4) (`M8.InCountRange M Θ C_η η`); the constants `c_tr, C_tr > 0`; "Fix
  `c_dens > 0` sufficiently small depending on `c_tr, C_tr` and then `c_loc > 0`": `∃ c_dens⁰, ∀ c_dens ≤ c_dens⁰, ∀ c_loc > 0`;
  the cells `M8.countCell` of side `k = ⌊Θ^{1/4}⌋` (indices below `⌊Θ^{1.05}/k⌋`), ordered adjacent pairs `M8.CellsAdjacent`,
  good pairs `M8.IsGoodPair`.
* "For sufficiently large `M, Θ`": `∃ M₀ Θ₀` after all fixed parameters.
* "Let `c_cut = e^{-C_cut Θ}` with `C_cut > 10 + 2C_η`" (`M8.cCut`), quantified with `D` before `C_D, M₀, Θ₀`.
* "For a fixed integer `0 ≤ p < Θ^{0.003}`" (proof of Lemma 13.11) and "For the given rows": `p` and the `p + 1` auxiliary rows `A`
  (deterministic,
  independent of `H`) are quantified before the probability; the bound is uniform in them ("uniformly in the rows").
* "outside probability `e^{-(D+5)Θ}`, simultaneously for every list `𝓔₀` and all coordinate sets `𝓔, 𝓔'` in `Λ'` of equal size at
  most `m_cells m_rows`": `𝓔₀` an injective list of `p` coordinates at sites of `Λ'₀`; `𝓔, 𝓔'` injective maps from `Fin N`,
  `N ≤ m_cells m_rows`, into the orbitals of `Λ'`.
* "wherever (13.32) is defined": `Φ'_{·𝓔₀}` invertible; "and `max_{i∈𝓔'}|w_i| ≤ c_cut^{-1}`".
* (13.34): `|det G'_{𝓔𝓔'}| ∏_{b∈𝓔}|w_b| ≤ e^{C_DΘ} ∏_{i∈𝓔'} max(c_cut, |w_i|)` with `w = M8.interpRow`,
  `G' = M8.interpResolvent`.

Uses: Lemma 13.13 (step 1).

Not vacuous: the event is a nontrivial restriction on `H`.

Words of the proof: (13.33); real Jacobian of a projection; multiplicity bound `(m')^m` for regular solutions; dyadic
grouping; change of variables with the density bound from (H); union bound. -/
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
  ∀ p : ℕ, (p : ℝ) < Θ ^ (0.003 : ℝ) → ∀ A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ,
    let ccut := M8.cCut Ccut Θ
    P {ω | ∃ (𝓔₀ : Fin p → Λ × Fin M), Function.Injective 𝓔₀ ∧ (∀ i, (𝓔₀ i).1.1 ∈ M8.cornerSubcube corner ε Θ) ∧
        IsUnit ((((A * (((Real.sqrt η : ℝ) : ℂ) • G ω)).submatrix Fin.castSucc id)).submatrix id 𝓔₀) ∧
        ∃ (N : ℕ) (e e' : Fin N → Λ × Fin M), N ≤ M8.mCells Θ * M8.mRows Θ ∧
          Function.Injective e ∧ Function.Injective e' ∧ (∀ i, (e i).1.1 ∈ Λ' ∧ (e' i).1.1 ∈ Λ') ∧
          (∀ i, ‖M8.interpRow η (G ω) A 𝓔₀ (e' i)‖ ≤ ccut⁻¹) ∧
          ¬ (‖((M8.interpResolvent η (G ω) A 𝓔₀).submatrix e e').det‖ * ∏ i, ‖M8.interpRow η (G ω) A 𝓔₀ (e i)‖ ≤
              Real.exp (CD * Θ) * ∏ i, max ccut ‖M8.interpRow η (G ω) A 𝓔₀ (e' i)‖)} ≤
      ENNReal.ofReal (Real.exp (-((D + 5) * Θ)))

end QD.M8Jacobian
