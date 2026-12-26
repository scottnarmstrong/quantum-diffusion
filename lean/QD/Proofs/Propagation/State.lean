module

public import QD.Proofs.Propagation.Stop
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Proposition 11.1: the state process of the common stop

Source: (the common stop `σ`, "the first time at which one of the conditions fails"). The conditions
of the stop at a time `t` are conditions on the triple `(t, H'_t, H'_{s_J})`: the branches of Proposition 5.1 at `t` and at `s_J`
are functions of it. The triple lives in the metric space `ℝ × (ι → ι → ℂ) × (ι → ι → ℂ)` (the matrices as plain functions,
with the product metric, the topology of matrices), it is adapted to the filtration of the input and continuous in time for a
path with continuous input. The set `K` of the patch is the paths that do not start in the closed set of the conditions, together
with a null set; it is known at `s_J` in `ℱ₂`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

/-- The state space of the common stop: time, input, input at `s_J`. -/
abbrev State (ι : Type) := ℝ × (ι → ι → ℂ) × (ι → ι → ℂ)

variable {Ω ι : Type}

/-- The state process `(t, H_t, H_{s_J})`. -/
def state (sJ : ℝ≥0) (H : ℝ≥0 → Ω → Matrix ι ι ℂ) (t : ℝ≥0) (ω : Ω) : State ι :=
  ((t : ℝ), (H t ω : ι → ι → ℂ), (H sJ ω : ι → ι → ℂ))

lemma measurable_state {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ}
    (hH : ∀ t, sJ ≤ t → Measurable[ℱ t] (H t)) {t : ℝ≥0} (ht : sJ ≤ t) : Measurable[ℱ t] (state sJ H t) := by
  have h0 : Measurable[ℱ t] (H sJ) := (hH sJ le_rfl).mono (ℱ.mono ht) le_rfl
  exact measurable_const.prodMk ((hH t ht).prodMk h0)

lemma continuous_state {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ} {ω : Ω} (hH : Continuous fun t => H t ω) :
    Continuous fun t => state sJ H t ω :=
  NNReal.continuous_coe.prodMk (hH.prodMk continuous_const)

/-- The state process from `s_J` on; before `s_J` it is the constant `0` (the stop only looks at times from `s_J` on, and
`ExitStopping` asks adaptedness at every time). -/
noncomputable def stateFrom (sJ : ℝ≥0) (H : ℝ≥0 → Ω → Matrix ι ι ℂ) (t : ℝ≥0) (ω : Ω) : State ι :=
  open Classical in if sJ ≤ t then state sJ H t ω else 0

lemma stateFrom_of_le {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ} {t : ℝ≥0} (ht : sJ ≤ t) (ω : Ω) :
    stateFrom sJ H t ω = state sJ H t ω := by
  simp [stateFrom, ht]

lemma measurable_stateFrom {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ}
    (hH : ∀ t, sJ ≤ t → Measurable[ℱ t] (H t)) (t : ℝ≥0) : Measurable[ℱ t] (stateFrom sJ H t) := by
  by_cases h : sJ ≤ t
  · rw [show stateFrom sJ H t = state sJ H t from funext (stateFrom_of_le h)]
    exact measurable_state hH h
  · rw [show stateFrom sJ H t = fun _ => 0 from funext fun ω => by simp [stateFrom, h]]
    exact measurable_const

lemma stateFrom_eventuallyEq {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ} {ω : Ω} {t : ℝ≥0} (ht : sJ < t) :
    (fun u => stateFrom sJ H u ω) =ᶠ[𝓝 t] fun u => state sJ H u ω := by
  filter_upwards [lt_mem_nhds ht] with u hu
  exact stateFrom_of_le hu.le ω

/-- Continuity of the state process after `s_J`. -/
lemma continuousAt_stateFrom {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ} {ω : Ω} (hH : Continuous fun t => H t ω)
    {t : ℝ≥0} (ht : sJ < t) : ContinuousAt (fun u => stateFrom sJ H u ω) t :=
  ((continuous_state hH).continuousAt).congr (stateFrom_eventuallyEq ht).symm

/-- Right-continuity of the state process from `s_J` on. -/
lemma continuousWithinAt_stateFrom {sJ : ℝ≥0} {H : ℝ≥0 → Ω → Matrix ι ι ℂ} {ω : Ω} (hH : Continuous fun t => H t ω)
    {t : ℝ≥0} (ht : sJ ≤ t) : ContinuousWithinAt (fun u => stateFrom sJ H u ω) (Ici t) t := by
  refine ((continuous_state hH).continuousWithinAt).congr (fun u hu => ?_) (stateFrom_of_le ht ω)
  exact stateFrom_of_le (ht.trans hu) ω

/-- The set `K` of the patch, for a closed set `F` of states and a null set `N`: known at `s_J` in `ℱ₂`. -/
lemma measurableSet_patch [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {sJ : ℝ≥0}
    {H : ℝ≥0 → Ω → Matrix ι ι ℂ} (hH : Measurable[filt₂ P ℱ sJ] (H sJ)) {F : Set (State ι)} (hF : IsClosed F)
    {N : Set Ω} (hN : MeasurableSet N) (hN0 : P N = 0) :
    MeasurableSet[filt₂ P ℱ sJ] ({ω | stateFrom sJ H sJ ω ∉ F} ∪ N) := by
  refine MeasurableSet.union ?_ (measurableSet_filt₂_of_null ℱ hN hN0 sJ)
  have hm : Measurable[filt₂ P ℱ sJ] (stateFrom sJ H sJ) := by
    rw [show stateFrom sJ H sJ = state sJ H sJ from funext (stateFrom_of_le le_rfl)]
    exact measurable_const.prodMk (hH.prodMk hH)
  exact (hF.measurableSet.compl).preimage hm

/-- The state space is a Borel metric space (the hypotheses of `ExitStopping`). -/
example [Fintype ι] : BorelSpace (State ι) := inferInstance

end QD.Propagation
