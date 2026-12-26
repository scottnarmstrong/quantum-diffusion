module

public import QD.Lib.M8Stretch.ItoSetup
public import QD.Lib.ItoWindow

/-!
# `QD.Lib.M8Stretch`: the progressive cuts of the coefficients

On a stretch (`QD.Lib.M8Stretch.ItoSetup`) the state `(H', g)` is adapted from `s_in` on and continuous on `[s_in, σ]`, so,
cut to `[s_in, σ]`, it is progressive (`QD.Lib.ItoWindow.isStronglyProgressive_cut`); so is every measurable function of the time
and the state cut to `[s_in, σ]` or to `(s_in, σ]` (the integrands of `QD.M3.IsPairIncrement` and `QD.M3.IsDampedMoment`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.ItoWindow

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn sFin : ℝ≥0}
  {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

namespace ItoSetup

/-- The state cut to `[s_in, σ]` is progressive. -/
lemma progressive_state (h : ItoSetup P ℱ W S z sIn sFin σ H' g) :
    IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then state H' g t ω else 0 :=
  isStronglyProgressive_cut h.isStopping (fun _ ht => h.measurable_state ht) h.continuousOn_state

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A measurable function of the time and the state, cut to `[s_in, σ]`, is progressive. -/
lemma progressive_comp (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {Φ : ℝ≥0 × InState Λ M → F} (hΦ : Measurable Φ) :
    IsStronglyProgressive ℱ fun t ω => if sIn ≤ t ∧ t ≤ σ ω then Φ (t, state H' g t ω) else 0 :=
  isStronglyProgressive_cut_comp h.isStopping h.progressive_state hΦ

/-- A measurable function of the time and the state, cut to `(s_in, σ]`, is progressive. -/
lemma progressive_open (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {Φ : ℝ≥0 × InState Λ M → F} (hΦ : Measurable Φ) :
    IsStronglyProgressive ℱ fun t ω => if sIn < t ∧ t ≤ σ ω then Φ (t, state H' g t ω) else 0 := by
  have hΦ' : Measurable fun p : ℝ≥0 × InState Λ M => if sIn < p.1 then Φ p else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) hΦ measurable_const
  have e : (fun t ω => if sIn < t ∧ t ≤ σ ω then Φ (t, state H' g t ω) else 0) =
      fun t ω => if sIn ≤ t ∧ t ≤ σ ω then (fun p : ℝ≥0 × InState Λ M => if sIn < p.1 then Φ p else 0)
        (t, state H' g t ω) else 0 := by
    funext t ω
    by_cases h1 : sIn < t ∧ t ≤ σ ω
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1.le, h1.2⟩]
      exact (ite_eq_left (c := sIn < t) h1.1).symm
    · rw [ite_eq_right h1]
      by_cases h2 : sIn ≤ t ∧ t ≤ σ ω
      · rw [ite_eq_left h2]
        exact (ite_eq_right (c := sIn < t) fun h3 => h1 ⟨h3, h2.2⟩).symm
      · rw [ite_eq_right h2]
  rw [e]
  exact h.progressive_comp hΦ'

/-- Every real functional of a progressive process is progressive. -/
lemma progressive_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u) (ℓ : Module.Dual ℝ E) :
    IsStronglyProgressive ℱ fun t ω => ℓ (u t ω) :=
  fun i => (LinearMap.continuous_of_finiteDimensional ℓ).comp_stronglyMeasurable (hu i)

/-- The entries of a progressive process are progressive. -/
lemma progressive_entry {m n : Type*} {u : ℝ≥0 → Ω → (m → n → ℂ)} (hu : IsStronglyProgressive ℱ u) (p : m) (q : n) :
    IsStronglyProgressive ℱ fun t ω => u t ω p q :=
  fun i => (continuous_apply q).comp_stronglyMeasurable ((continuous_apply p).comp_stronglyMeasurable (hu i))

end ItoSetup

end QD.Lib.M8Stretch
