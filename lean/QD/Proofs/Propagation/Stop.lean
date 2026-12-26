module

public import QD.Lib.RegularStop

/-!
# Proposition 11.1: the common stop with the bad-start patch

Source: ("Let `σ` be the first time at which one of the conditions ... fails"). The stop is the exit
time `exitNN` of a closed condition `X_t ∈ F` on an `ℱ₂`-adapted right-continuous process, replaced by `s_in` on a set `K` known
at `s_in` (the paths that do not start in `F`, and the null set of bad paths). It is an
`ℱ₂`-stopping time with values in `[s_in, s_fin]`; off `K`, the condition holds at every time up to and including the stop, for a
path continuous up to the stop.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Ω E : Type}

/-- The common stop: `s_in` on `K`, the exit time of `X_t ∈ F` elsewhere. -/
noncomputable def stopAt (sIn sF : ℝ≥0) (X : ℝ≥0 → Ω → E) (F : Set E) (K : Set Ω) (ω : Ω) : ℝ≥0 :=
  open Classical in if ω ∈ K then sIn else exitNN sIn sF X F ω

lemma stopAt_mem {sIn sF : ℝ≥0} (hs : sIn ≤ sF) (X : ℝ≥0 → Ω → E) (F : Set E) (K : Set Ω) (ω : Ω) :
    sIn ≤ stopAt sIn sF X F K ω ∧ stopAt sIn sF X F K ω ≤ sF := by
  unfold stopAt
  split_ifs
  · exact ⟨le_rfl, hs⟩
  · exact exitNN_mem X F ω hs

lemma stopAt_of_mem {sIn sF : ℝ≥0} {X : ℝ≥0 → Ω → E} {F : Set E} {K : Set Ω} {ω : Ω} (hω : ω ∈ K) :
    stopAt sIn sF X F K ω = sIn := by
  simp [stopAt, hω]

lemma stopAt_of_notMem {sIn sF : ℝ≥0} {X : ℝ≥0 → Ω → E} {F : Set E} {K : Set Ω} {ω : Ω} (hω : ω ∉ K) :
    stopAt sIn sF X F K ω = exitNN sIn sF X F ω := by
  simp [stopAt, hω]

/-- **The common stop is a stopping time** of `ℱ₂`. -/
theorem isStoppingTime_stopAt (hex : QD.ExitStopping.Stmt) {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {sIn sF : ℝ≥0} (hs : sIn ≤ sF)
    (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable[filt₂ P ℱ t] (X t))
    (hXr : ∀ ω (t : ℝ≥0), sIn ≤ t → t < sF → ContinuousWithinAt (fun u => X u ω) (Ici t) t) {F : Set E}
    (hF : IsClosed F) {K : Set Ω} (hK : MeasurableSet[filt₂ P ℱ sIn] K) :
    IsStoppingTime (filt₂ P ℱ) (fun ω => (stopAt sIn sF X F K ω : WithTop ℝ≥0)) := by
  classical
  have h := isStoppingTime_patch hK (isStoppingTime_exitNN hex hs X hX hXr hF) fun ω => (exitNN_mem X F ω hs).1
  refine (congrArg (IsStoppingTime (filt₂ P ℱ)) (funext fun ω => ?_)).mp h
  by_cases hω : ω ∈ K
  · rw [stopAt_of_mem hω]
    simp only [hω, ite_true]
  · rw [stopAt_of_notMem hω]
    simp only [hω, ite_false]

/-- **The condition holds up to and including the exit**, for a path that starts in the closed set `F` and is continuous from
the left at the time. -/
theorem mem_of_le_exitNN [TopologicalSpace E] {sIn sF : ℝ≥0} (hs : sIn ≤ sF) {X : ℝ≥0 → Ω → E} {F : Set E}
    (hF : IsClosed F) {ω : Ω} (hstart : X sIn ω ∈ F) {t : ℝ≥0} (hst : sIn ≤ t) (ht : t ≤ exitNN sIn sF X F ω)
    (hcont : ContinuousWithinAt (fun u => X u ω) (Iio t) t) : X t ω ∈ F := by
  rcases hst.eq_or_lt with h | h
  · exact h ▸ hstart
  · have hne : (𝓝[Ioo sIn t] t).NeBot := right_nhdsWithin_Ioo_neBot h
    have hlim : Tendsto (fun u => X u ω) (𝓝[Ioo sIn t] t) (𝓝 (X t ω)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
    refine hF.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => ?_)
    exact mem_of_lt_exitNN hs hu.1.le (lt_of_lt_of_le hu.2 ht)

/-- Off `K`, the condition holds at every time from `s_in` up to and including the stop. -/
theorem mem_of_le_stopAt [TopologicalSpace E] {sIn sF : ℝ≥0} (hs : sIn ≤ sF) {X : ℝ≥0 → Ω → E} {F : Set E}
    (hF : IsClosed F) {K : Set Ω} {ω : Ω} (hstart : X sIn ω ∈ F) {t : ℝ≥0} (hst : sIn ≤ t)
    (ht : t ≤ stopAt sIn sF X F K ω) (hcont : ContinuousWithinAt (fun u => X u ω) (Iio t) t) : X t ω ∈ F := by
  by_cases hω : ω ∈ K
  · rw [stopAt_of_mem hω] at ht
    exact le_antisymm ht hst ▸ hstart
  · rw [stopAt_of_notMem hω] at ht
    exact mem_of_le_exitNN hs hF hstart hst ht hcont

end QD.Propagation
