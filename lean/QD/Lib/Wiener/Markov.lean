module

public import QD.Lib.Wiener.Brownian.Existence.OneSided

/-!
# Library: Wiener measure on `C(ℝ≥0, ℝ)` and the weak Markov property of the coordinate process

`wiener` is the law on continuous paths `C(ℝ≥0, ℝ)` (Borel σ-algebra of the compact-open topology) under which the coordinate
process is a real Brownian motion (`existsUnique_isBrownianReal_eval`, adapted from DirectedLandscapeDOV). For a time `t`, the
path stopped at `t` (`stopPath t`) and the path of the increments after `t` (`shiftPath t`) are independent under `wiener`, and the
latter has law `wiener` (Mathlib's `IsPreBrownianReal.indepFun_shift` and `IsBrownianReal.shift`, and uniqueness of the law).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.Lib.Wiener

/-- The path `w` stopped at time `t`: `s ↦ w (min s t)`. -/
def stopPath (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  w.comp ⟨fun s => min s t, continuous_id.min continuous_const⟩

/-- The increments of the path `w` after time `t`: `u ↦ w (t + u) - w t`. -/
def shiftPath (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u => w (t + u) - w t, (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

@[simp] lemma stopPath_apply (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) (s : ℝ≥0) : stopPath t w s = w (min s t) := rfl

@[simp] lemma shiftPath_apply (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) : shiftPath t w u = w (t + u) - w t := rfl

lemma stopPath_stopPath {s t : ℝ≥0} (hst : s ≤ t) (w : C(ℝ≥0, ℝ)) : stopPath s (stopPath t w) = stopPath s w := by
  ext r
  simp only [stopPath_apply]
  rw [min_eq_left ((min_le_right r s).trans hst)]

/-- A map into continuous paths whose evaluations are measurable for `mZ` generates a σ-algebra below `mZ`. -/
lemma comap_le_of_eval {Z : Type*} [mZ : MeasurableSpace Z] {g : Z → C(ℝ≥0, ℝ)} (h : ∀ s, Measurable fun z => g z s) :
    MeasurableSpace.comap g inferInstance ≤ mZ :=
  (ContinuousMap.measurable_iff_eval.2 h).comap_le

lemma measurable_stopPath (t : ℝ≥0) : Measurable (stopPath t) :=
  ContinuousMap.measurable_iff_eval.2 fun s => ContinuousMap.measurable_eval (min s t)

lemma measurable_shiftPath (t : ℝ≥0) : Measurable (shiftPath t) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    (ContinuousMap.measurable_eval (t + u)).sub (ContinuousMap.measurable_eval t)

/-- Wiener measure: the law on continuous paths under which the coordinate process is a real Brownian motion. -/
noncomputable def wiener : Measure C(ℝ≥0, ℝ) :=
  (existsUnique_isBrownianReal_eval.exists.choose : ProbabilityMeasure C(ℝ≥0, ℝ))

instance isProbabilityMeasure_wiener : IsProbabilityMeasure wiener := by
  unfold wiener
  infer_instance

lemma isBrownianReal_wiener : IsBrownianReal (fun u w => w u) wiener :=
  existsUnique_isBrownianReal_eval.exists.choose_spec

/-- The finite-dimensional restriction of a continuous path is measurable. -/
lemma measurable_restrict_path (I : Finset ℝ≥0) : Measurable fun w : C(ℝ≥0, ℝ) => I.restrict fun x => w x :=
  Measurable.of_eval fun u => ContinuousMap.measurable_eval (u : ℝ≥0)

/-- The evaluations of a random path form a Brownian motion when its law makes the coordinate process Brownian. -/
lemma isBrownianReal_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {g : Ω → C(ℝ≥0, ℝ)}
    (hg : Measurable g) (h : IsBrownianReal (fun u w => w u) (P.map g)) :
    IsBrownianReal (fun u ω => g ω u) P where
  hasLaw I :=
    { aemeasurable := ((measurable_restrict_path I).comp hg).aemeasurable
      map_eq := by
        rw [← (h.hasLaw I).map_eq, Measure.map_map (measurable_restrict_path I) hg]
        rfl }
  cont := Filter.Eventually.of_forall fun ω => (g ω).continuous

/-- **Weak Markov property** of Wiener measure: the path stopped at `t` and the increments after `t` are independent. -/
theorem indepFun_stopPath_shiftPath (t : ℝ≥0) : IndepFun (stopPath t) (shiftPath t) wiener := by
  have h := isBrownianReal_wiener.toIsPreBrownianReal.indepFun_shift t
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h.symm ?_) ?_
  · refine comap_le_of_eval (mZ := MeasurableSpace.comap (fun (w : C(ℝ≥0, ℝ)) (s : Set.Iic t) => w s) inferInstance)
      fun s => ?_
    exact (measurable_pi_apply (X := fun _ : Set.Iic t => ℝ) ⟨min s t, min_le_right s t⟩).comp (comap_measurable _)
  · refine comap_le_of_eval
      (mZ := MeasurableSpace.comap (fun (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) => w (t + u) - w t) inferInstance) fun u => ?_
    exact (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) u).comp (comap_measurable _)

end QD.Lib.Wiener
