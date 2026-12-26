module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftDisplacement
public import QD.Proofs.FollmerDrift.FollmerCompensated

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer
open scoped ENNReal NNReal

namespace QD.FollmerDrift.Lit.Foellmer

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞} {χ : EuclideanSpace ℝ ι → ℝ}

open scoped Classical in
/-- The innovation path: `w - ∫₀^· β` where the drift is time-integrable, and `w` elsewhere. -/
noncomputable def innovationPath {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : IsEndpointDensity f) (w : WienerPath ι) :
    WienerPath ι :=
  if h : Integrable (driftProcess f hf w) (volume : Measure unitInterval) then
    compensatedPath w (driftProcess f hf w) h
  else w

theorem innovationPath_of_integrable (hf : IsEndpointDensity f) {w : WienerPath ι}
    (h : Integrable (driftProcess f hf w) (volume : Measure unitInterval)) :
    innovationPath f hf w = compensatedPath w (driftProcess f hf w) h := by
  rw [innovationPath, dite_eq_left h]

theorem ae_innovationPath_apply (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(endpointTilt ι f), ∀ t : unitInterval,
      innovationPath f hf w t = w t - ∫ s in Set.Iic t, driftProcess f hf w s := by
  filter_upwards [ae_integrable_driftProcess hf] with w hw
  intro t
  rw [innovationPath_of_integrable hf hw, compensatedPath_apply]

theorem ae_innovationPath_sub (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(endpointTilt ι f), ∀ s t : unitInterval, s ≤ t →
      innovationPath f hf w t - innovationPath f hf w s =
        (w t - w s) - ∫ r in Set.Ioc s t, driftProcess f hf w r := by
  filter_upwards [ae_integrable_driftProcess hf] with w hw
  intro s t hst
  rw [innovationPath_of_integrable hf hw]
  exact compensatedPath_sub_compensatedPath _ hw hst

theorem ae_innovationPath_apply_zero (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(endpointTilt ι f), innovationPath f hf w 0 = 0 := by
  have hstart := (endpointTilt_absolutelyContinuous (ι := ι) f).ae_le (start_wienerMeasure ι)
  filter_upwards [ae_integrable_driftProcess hf, hstart] with w hw hz
  rw [innovationPath_of_integrable hf hw, compensatedPath_apply_zero, hz]

open scoped Classical in
private theorem measurable_compensation {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → WienerPath ι} (hW : Measurable W)
    {β : Ω → unitInterval → EuclideanSpace ℝ ι}
    (hβ : Measurable (Function.uncurry β)) :
    Measurable (fun ω => if h : Integrable (β ω) volume then
      compensatedPath (W ω) (β ω) h else W ω) := by
  classical
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hset : MeasurableSet {ω | Integrable (β ω) volume} :=
    _root_.measurableSet_integrable hβ.stronglyMeasurable
  have heval : Measurable fun ω => W ω t := (continuous_eval_const t).measurable.comp hW
  have hm : Measurable (fun ω => if ω ∈ {ω | Integrable (β ω) volume} then
      W ω t - ∫ s in Set.Iic t, β ω s else W ω t) :=
    (heval.sub (measurable_setIntegral_Iic hβ t)).ite hset heval
  refine (show (fun ω => (if h : Integrable (β ω) volume then
      compensatedPath (W ω) (β ω) h else W ω) t) =
      (fun ω => if ω ∈ {ω | Integrable (β ω) volume} then
        W ω t - ∫ s in Set.Iic t, β ω s else W ω t) from ?_) ▸ hm
  funext ω
  by_cases h : Integrable (β ω) volume <;> simp [h, compensatedPath_apply]

theorem measurable_innovationPath (hf : IsEndpointDensity f) :
    Measurable (innovationPath f hf) :=
  measurable_compensation measurable_id (measurable_uncurry_driftProcess hf)

theorem stronglyAdapted_innovationPath (hf : IsEndpointDensity f) :
    StronglyAdapted (augmentedFiltration (wienerFiltration ι) (endpointTilt ι f))
      (fun (t : unitInterval) (w : WienerPath ι) => innovationPath f hf w t) := by
  intro t
  have hraw : Measurable[wienerFiltration ι t]
      (fun w : WienerPath ι => w t - ∫ s in Set.Iic t, driftProcess f hf w s) :=
    (measurable_eval_wienerFiltration le_rfl).sub
      (stronglyMeasurable_setIntegral_Iic t (isStronglyProgressive_driftProcess hf t)).measurable
  have hfilled : Measurable (fun w : WienerPath ι => innovationPath f hf w t) :=
    (continuous_eval_const t).measurable.comp (measurable_innovationPath hf)
  have heq : (fun w : WienerPath ι => w t - ∫ s in Set.Iic t, driftProcess f hf w s)
      =ᵐ[endpointTilt ι f] fun w => innovationPath f hf w t := by
    filter_upwards [ae_innovationPath_apply hf] with w hw using (hw t).symm
  exact (measurable_augmentedFiltration_of_ae_eq
    (wienerFiltration ι) hraw hfilled heq).stronglyMeasurable

end QD.FollmerDrift.Lit.Foellmer
