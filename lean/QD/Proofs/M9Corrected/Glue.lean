module

public import QD.Defs.M9.Event
public import Mathlib.Analysis.SpecialFunctions.Exp
public import QD.Lib.GridDiameter
public import QD.Lib.GridBoxCells

/-!
# Small facts for the assembly of Lemma 14.16

The union bound of the two bad events (the selection fails with probability
`e^{-4Θ_sel}`, the propagation from `J_-` with probability `exp(-J_-^{0.00002})`), and the cells of a grid as boxes of
bounded diameter (the grid hypothesis of Lemma 14.12).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.M9Corrected

/-- **Union bound.** If `A` fails with probability at most `x`, `B ∧ ¬C` has probability at most `y`, `A` implies `B` and
`A ∧ C` implies `D`, then `D` fails with probability at most `x + y` (no measurability). -/
lemma measure_bad_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A B C D : Ω → Prop} {x y : ℝ≥0∞}
    (hA : P {ω | ¬ A ω} ≤ x) (hB : P {ω | B ω ∧ ¬ C ω} ≤ y) (hAB : ∀ ω, A ω → B ω) (hD : ∀ ω, A ω → C ω → D ω) :
    P {ω | ¬ D ω} ≤ x + y := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add hA hB))
  by_cases h : A ω
  · exact Or.inr ⟨hAB ω h, fun hC => hω (hD ω h hC)⟩
  · exact Or.inl h

/-- The final sum of probabilities. -/
lemma prob_sum_le {u e₂ e₃ : ℝ} (h : 2 * Real.exp (-e₃) ≤ Real.exp (-e₂)) :
    ENNReal.ofReal (Real.exp (-4 * u)) + (ENNReal.ofReal (Real.exp (-e₃)) + ENNReal.ofReal (Real.exp (-e₃))) ≤
      ENNReal.ofReal (Real.exp (-4 * u) + Real.exp (-e₂)) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The cells of a grid of level `ℓ > 0` are boxes of diameter at most `3ℓ`. -/
lemma cells_facts {ℓ : ℕ} (hℓ : 0 < ℓ) {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢) :
    ∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 3 * ℓ := by
  intro Q hQ
  obtain ⟨lo, hi, hlh, hQe, -⟩ := QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ h hQ
  refine ⟨⟨lo, hi, hlh, hQe⟩, fun x hx y hy => ?_⟩
  have h1 : supDist x y ≤ M3.gridDiameter 𝒢 :=
    (Finset.le_sup (f := fun y => supDist x y) hy).trans
      ((Finset.le_sup (f := fun x => Q.sup fun y => supDist x y) hx).trans
        (Finset.le_sup (f := fun Q => Q.sup fun x => Q.sup fun y => supDist x y) hQ))
  have h2 := QD.Lib.GridDiameter.gridDiameter_le h
  exact_mod_cast h1.trans h2

end QD.M9Corrected
