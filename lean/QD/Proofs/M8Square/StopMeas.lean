module

public import QD.Proofs.M8Square.StretchIto
public import QD.Lib.FContState.BStateProg

/-!
# Lemma 13.10, Step 3: joint measurability of a process stopped at `σ` and clamped to `[s_in, σ]`

Lean's business (proof of Lemma 13.10 integrates the upper drift in time and takes expectations; Tonelli needs the
stopped process jointly measurable).

* `measurable_clamp`: a process `F` known at every time `≥ s_in` and continuous on `[s_in, σ]` (`σ ≥ s_in` a stopping time) has
  `(s, ω) ↦ F (s_in ∨ (s ∧ σ ω)) ω` jointly measurable (`QD.Lib.FContState.measurable_stoppedValue` at each time, continuity in
  `s`, `measurable_uncurry_of_continuous_of_measurable`).
* `measurable_of_le_fin`: a stopping time bounded by `s_fin` is measurable.
* `measurable_stop_of_setup`, `measurable_clamp_comp`: in the Itô setting of a stretch, every measurable function of the time and of the state at
  `s_in ∨ (s ∧ σ)` is jointly measurable.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.FContState

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

section Clamp

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {F : ℝ≥0 → Ω → E} {σ : Ω → ℝ≥0} {sIn : ℝ≥0}

lemma min_max_eq_max_min {a s b : ℝ≥0} (hab : a ≤ b) : min (max a s) b = max a (min s b) := by
  rcases le_total s a with h | h
  · rw [max_eq_left h, min_eq_left hab, max_eq_left ((min_le_left _ _).trans h)]
  · rw [max_eq_right h, max_eq_right (le_min h hab)]

/-- **The clamped stopped process is jointly measurable.** -/
theorem measurable_clamp (hF : ∀ t, sIn ≤ t → Measurable[ℱ t] (F t))
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (hin : ∀ ω, sIn ≤ σ ω)
    (hc : ∀ ω, ContinuousOn (fun t => F t ω) (Icc sIn (σ ω))) :
    Measurable fun p : ℝ≥0 × Ω => F (max sIn (min p.1 (σ p.2))) p.2 := by
  classical
  let F' : ℝ≥0 → Ω → E := fun t => if sIn ≤ t then F t else fun _ => 0
  have hF' : StronglyAdapted ℱ F' := fun t => by
    by_cases ht : sIn ≤ t
    · simp only [F', ht, ↓reduceIte]
      exact (hF t ht).stronglyMeasurable
    · simp only [F', ht, ↓reduceIte]
      exact stronglyMeasurable_const
  have hc' : ∀ ω, ContinuousOn (fun t => F' t ω) (Icc sIn (σ ω)) := fun ω =>
    (hc ω).congr fun t ht => by simp only [F', ht.1, ↓reduceIte]
  have e : ∀ s ω, F (max sIn (min s (σ ω))) ω = F' (min (max sIn s) (σ ω)) ω := fun s ω => by
    rw [min_max_eq_max_min (hin ω)]
    simp only [F', le_max_left, ↓reduceIte]
  refine measurable_uncurry_of_continuous_of_measurable (u := fun s ω => F (max sIn (min s (σ ω))) ω)
    (fun ω => ?_) (fun s => ?_)
  · refine (hc ω).comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun s => ?_
    exact ⟨le_max_left _ _, max_le (hin ω) (min_le_right _ _)⟩
  · have h := (measurable_stoppedValue hF' hσ hin hc' (le_max_left sIn s)).mono (ℱ.le _) le_rfl
    exact (congrArg Measurable (funext fun ω => (e s ω).symm)).mp h

end Clamp

/-- A stopping time bounded by `s_fin` is measurable. -/
lemma measurable_of_le_fin {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0)))
    {sFin : ℝ≥0} (hle : ∀ ω, σ ω ≤ sFin) : Measurable σ := by
  have e : σ = fun ω => min sFin (σ ω) := funext fun ω => (min_eq_right (hle ω)).symm
  rw [e]
  exact (measurable_min_stop hσ sFin).mono (ℱ.le _) le_rfl

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
  {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {g : ℝ≥0 → Ω → Λ → ℂ}

/-- The stop of the Itô setting is measurable. -/
lemma measurable_stop_of_setup (h : ItoSetup P ℱ W S z sIn sFin σ H' g) : Measurable σ :=
  measurable_of_le_fin h.isStopping h.le_fin

/-- **A measurable function of the time and the state at `s_in ∨ (s ∧ σ)` is jointly measurable.** -/
lemma measurable_clamp_comp (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {β : Type*} {mβ : MeasurableSpace β}
    {Φ : ℝ≥0 × InState Λ M → β} (hΦ : Measurable Φ) :
    Measurable fun p : ℝ≥0 × Ω =>
      Φ (max sIn (min p.1 (σ p.2)), ItoSetup.state H' g (max sIn (min p.1 (σ p.2))) p.2) := by
  have h1 : Measurable fun p : ℝ≥0 × Ω => max sIn (min p.1 (σ p.2)) :=
    measurable_const.max (measurable_fst.min ((measurable_stop_of_setup h).comp measurable_snd))
  exact hΦ.comp (h1.prodMk (measurable_clamp (fun t ht => h.measurable_state ht) h.isStopping h.start_le
    h.continuousOn_state))

end QD.M8Square
