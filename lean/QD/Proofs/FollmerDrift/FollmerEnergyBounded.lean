module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerEntropyDerivative
public import QD.Proofs.FollmerDrift.FollmerEndpointEntropy
public import QD.Proofs.FollmerDrift.BridgeLiftProcess
public import QD.Proofs.FollmerDrift.BridgeLiftDriftMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Energy of bounded endpoint densities

The entropy derivative integrated in time for the Wiener endpoint tilt.

## Main results

* `integral_regularizedDriftEnergy_eq_regularizedHeatEntropy`: the regularized window identity.
* `lintegral_lintegral_sq_driftProcess_Iic_eq_entropy_of_bounded`: the unregularized window.
* `lintegral_lintegral_sq_driftProcess_eq_two_mul_klDiv_of_bounded`: energy `2 KL`, bounded.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift QD.FollmerDrift.Wiener
open scoped ENNReal NNReal Topology Interval

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


private theorem heatDensity_le_bound {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) (t : unitInterval) (x : (EuclideanSpace ℝ ι)) :
    heatDensity f t x ≤ (B : ℝ≥0∞) := by
  unfold heatDensity
  simpa only [lintegral_const, measure_univ, mul_one] using
    (lintegral_mono (μ := gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) fun z => hB (x + z))

private theorem toReal_heatDensity_le_bound {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) (t : unitInterval) (x : (EuclideanSpace ℝ ι)) :
    (heatDensity f t x).toReal ≤ (B : ℝ) := by
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (heatDensity_le_bound hB t x)

private theorem measurable_heatDensity_eval_uncurry {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : (WienerPath ι) × unitInterval => heatDensity f p.2 (p.1 p.2)) := by
  exact (measurable_heatDensity hf).comp (measurable_snd.prodMk (by fun_prop))

private theorem integral_endpointTilt_eq_integral_heatDensity_mul {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) (t : unitInterval) {g : (WienerPath ι) → ℝ}
    (hg : Measurable[wienerFiltration ι t] g) :
    (∫ w, g w ∂endpointTilt ι f) =
      ∫ w, (heatDensity f t (w t)).toReal * g w ∂wienerMeasure ι := by
  let m := wienerFiltration ι t
  have hm := (wienerFiltration ι).le t
  have hHg : Measurable[m] (fun w : (WienerPath ι) => heatDensity f t (w t)) :=
    measurable_heatDensity_eval hf.measurable t
  have hfinite : ∀ᵐ w ∂(wienerMeasure ι).trim hm, heatDensity f t (w t) < ⊤ := by
    let _ : MeasurableSpace (WienerPath ι) := m
    refine ae_lt_top hHg ?_
    rw [lintegral_trim hm hHg, lintegral_heatDensity_eval hf.measurable t, hf.lintegral_eq_one]
    exact ENNReal.one_ne_top
  rw [integral_trim (μ := endpointTilt ι f) hm hg.stronglyMeasurable,
    trim_endpointTilt_eq_withDensity hf.measurable t]
  let _ : MeasurableSpace (WienerPath ι) := m
  rw [integral_withDensity_eq_integral_toReal_smul hHg hfinite]
  exact (integral_trim (μ := wienerMeasure ι) hm
    (hHg.ennreal_toReal.mul hg).stronglyMeasurable).symm

private theorem measurable_driftProcess_wienerFiltration {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) (t : unitInterval) :
    Measurable[wienerFiltration ι t] (fun w : (WienerPath ι) => driftProcess f hf w t) := by
  by_cases ht : t ∈ Ioo (0 : unitInterval) 1
  · simp_rw [driftProcess_of_mem hf _ ht]
    let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
    exact (measurable_heatDrift_right hf ht).comp (measurable_eval_wienerFiltration le_rfl)
  · simpa only [driftProcess, dite_eq_right ht] using
      (measurable_const : Measurable[wienerFiltration ι t] (fun _ : (WienerPath ι) => (0 : (EuclideanSpace ℝ ι))))

private theorem gradient_eq_toReal_heatDensity_smul_driftProcess {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) {t : unitInterval} (ht : (t : ℝ) ∈ Ioo 0 1) (w : (WienerPath ι)) :
    gradient (fun x => (heatDensity f t x).toReal) (w t) =
      (heatDensity f t (w t)).toReal • driftProcess f hf w t := by
  have ht' := mem_unitInterval_Ioo_iff.mpr ht
  rw [driftProcess_of_mem hf w ht', toReal_heatDensity_smul_heatDrift hf ht']
  exact gradient_toReal_heatDensity hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)
    ht.1 ht.2 (w t)

/-- The regularized entropy derivative expressed directly as a weighted drift energy under
the endpoint tilt. -/
theorem hasDerivAt_integral_regularized_heatEntropy_eq_integral_driftProcess
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {ε : ℝ} (hε : 0 < ε)
    {t : unitInterval} (ht : (t : ℝ) ∈ Ioo 0 1) :
    HasDerivAt (fun u => ∫ w : (WienerPath ι),
      let s := projIcc 0 1 zero_le_one u
      let y := (heatDensity f s (w s)).toReal
      (y + ε) * Real.log (y + ε) ∂wienerMeasure ι)
      (1 / 2 * ∫ w : (WienerPath ι),
        let y := (heatDensity f t (w t)).toReal
        ‖driftProcess f hf w t‖ ^ 2 * (y / (y + ε)) ∂endpointTilt ι f) (t : ℝ) := by
  refine (hasDerivAt_integral_regularized_heatEntropy hf.measurable hB hε ht).congr_deriv ?_
  congr 1
  have hm : Measurable[wienerFiltration ι t] (fun w : (WienerPath ι) =>
      ‖driftProcess f hf w t‖ ^ 2 *
        ((heatDensity f t (w t)).toReal / ((heatDensity f t (w t)).toReal + ε))) := by
    let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
    have h := (measurable_heatDensity_eval hf.measurable t).ennreal_toReal
    exact ((measurable_driftProcess_wienerFiltration hf t).norm.pow_const 2).mul
      (h.div (h.add_const ε))
  rw [integral_endpointTilt_eq_integral_heatDensity_mul hf t hm]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [gradient_eq_toReal_heatDensity_smul_driftProcess hf ht w, norm_smul,
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  ring

private theorem map_volume_Iic_coe (T : unitInterval) :
    Measure.map ((↑) : unitInterval → ℝ) (volume.restrict (Iic T)) =
      volume.restrict (Icc (0 : ℝ) (T : ℝ)) := by
  have hcoe : ((↑) : unitInterval → ℝ) ⁻¹' Iic (T : ℝ) = Iic T := rfl
  rw [← hcoe,
    ← Measure.restrict_map unitInterval.measurableEmbedding_coe.measurable measurableSet_Iic,
    unitInterval.measurePreserving_coe.map_eq, Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext x
  change (x ≤ (T : ℝ) ∧ 0 ≤ x ∧ x ≤ 1) ↔ (0 ≤ x ∧ x ≤ (T : ℝ))
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans T.2.2⟩⟩

private noncomputable def regularizedHeatEntropy (f : (EuclideanSpace ℝ ι) → ℝ≥0∞) (ε u : ℝ) : ℝ :=
  ∫ w : (WienerPath ι),
    let t := projIcc 0 1 zero_le_one u
    let y := (heatDensity f t (w t)).toReal + ε
    y * Real.log y ∂wienerMeasure ι

private theorem continuousAt_regularizedHeatEntropy {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) (ε : ℝ) {u : ℝ} (hu : u < 1) :
    ContinuousAt (regularizedHeatEntropy f ε) u := by
  let t : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hφ : Continuous (fun x : ℝ => (x + ε) * Real.log (x + ε)) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (B : ℝ)) hφ.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact .of_forall fun s => (hφ.measurable.comp
      ((measurable_heatDensity_right hf (t s)).comp
        (continuous_eval_const (t s)).measurable).ennreal_toReal).aestronglyMeasurable
  · exact .of_forall fun s => ae_of_all _ fun w =>
      hC _ ⟨ENNReal.toReal_nonneg, toReal_heatDensity_le_bound hB (t s) (w (t s))⟩
  · refine ae_of_all _ fun w => ?_
    have ht : (t u : ℝ) < 1 := by
      change max 0 (min 1 u) < 1
      exact max_lt (by norm_num) ((min_le_right 1 u).trans_lt hu)
    have hmap : Continuous (fun s : ℝ => (t s, w (t s))) :=
      continuous_projIcc.prodMk (w.continuous.comp continuous_projIcc)
    have hcore : ContinuousAt (fun s => (heatDensity f (t s) (w (t s))).toReal) u :=
      ContinuousAt.comp (x := u)
        (f := fun s : ℝ => (t s, w (t s)))
        (g := fun q : unitInterval × (EuclideanSpace ℝ ι) => (heatDensity f q.1 q.2).toReal)
        (continuousAt_toReal_heatDensity_of_bounded hf hB ht) hmap.continuousAt
    exact hφ.continuousAt.comp (x := u) hcore

private noncomputable def regularizedDriftEnergy {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) (ε : ℝ) (w : (WienerPath ι)) (t : unitInterval) : ℝ :=
  let y := (heatDensity f t (w t)).toReal
  ‖driftProcess f hf w t‖ ^ 2 * (y / (y + ε))

private theorem measurable_regularizedDriftEnergy {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) (ε : ℝ) :
    Measurable (Function.uncurry (regularizedDriftEnergy hf ε)) := by
  have hY := (measurable_heatDensity_eval_uncurry hf.measurable).ennreal_toReal
  exact ((measurable_driftProcess hf).norm.pow_const 2).mul (hY.div (hY.add_const ε))

private theorem regularizedDriftEnergy_nonneg_le {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) {ε : ℝ} (hε : 0 < ε) (w : (WienerPath ι)) (t : unitInterval) :
    0 ≤ regularizedDriftEnergy hf ε w t ∧
      regularizedDriftEnergy hf ε w t ≤ ‖driftProcess f hf w t‖ ^ 2 := by
  have hy : 0 ≤ (heatDensity f t (w t)).toReal := ENNReal.toReal_nonneg
  constructor
  · unfold regularizedDriftEnergy
    dsimp only
    positivity
  · unfold regularizedDriftEnergy
    dsimp only
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_one (add_pos_of_nonneg_of_pos hy hε)).2 (le_add_of_nonneg_right hε.le))

private theorem integrable_sq_driftProcess_prod {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    {T : unitInterval} (hT : (T : ℝ) < 1) :
    Integrable (fun p : (WienerPath ι) × unitInterval => ‖driftProcess f hf p.1 p.2‖ ^ 2)
      ((endpointTilt ι f).prod (volume.restrict (Iic T))) := by
  let : IsProbabilityMeasure (endpointTilt ι f) := hf.isProbabilityMeasure_endpointTilt
  have hm := ((measurable_driftProcess hf).norm.pow_const 2).ennreal_ofReal
  have hfin := lintegral_lintegral_norm_sq_driftProcess_lt_top hf hT
  have hfin' : (∫⁻ p : (WienerPath ι) × unitInterval,
      ENNReal.ofReal (‖driftProcess f hf p.1 p.2‖ ^ 2)
        ∂((endpointTilt ι f).prod (volume.restrict (Iic T)))) ≠ ⊤ := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact hfin.ne
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin'

private theorem integral_comp_projIcc {G : unitInterval → ℝ} (hG : Measurable G)
    (T : unitInterval) :
    (∫ u in (0 : ℝ)..(T : ℝ), G (projIcc 0 1 zero_le_one u)) =
      ∫ t in Iic T, G t := by
  have hm : Measurable (fun u : ℝ => G (projIcc 0 1 zero_le_one u)) :=
    hG.comp continuous_projIcc.measurable
  rw [intervalIntegral.integral_of_le T.2.1, ← integral_Icc_eq_integral_Ioc,
    ← map_volume_Iic_coe T,
    integral_map unitInterval.measurableEmbedding_coe.measurable.aemeasurable
      hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change G (projIcc 0 1 zero_le_one (t : ℝ)) = _
  rw [projIcc_of_mem zero_le_one t.2]

private theorem intervalIntegrable_comp_projIcc {G : unitInterval → ℝ} (hG : Measurable G)
    {T : unitInterval} (hint : IntegrableOn G (Iic T)) :
    IntervalIntegrable (fun u => G (projIcc 0 1 zero_le_one u)) volume 0 (T : ℝ) := by
  have hm : Measurable (fun u : ℝ => G (projIcc 0 1 zero_le_one u)) :=
    hG.comp continuous_projIcc.measurable
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le T.2.1, IntegrableOn, ← map_volume_Iic_coe T,
    integrable_map_measure hm.aestronglyMeasurable
      unitInterval.measurableEmbedding_coe.measurable.aemeasurable]
  have heq : (fun u : ℝ => G (projIcc 0 1 zero_le_one u)) ∘
      ((↑) : unitInterval → ℝ) = G := funext fun t => by
    change G (projIcc 0 1 zero_le_one (t : ℝ)) = _
    rw [projIcc_of_mem zero_le_one t.2]
  rw [heq]
  exact hint

/-- On a finite window, the change of regularized entropy equals half the weighted drift
energy. This identity uses the endpoint tilt and the time Lebesgue measure on the same path. -/
theorem integral_regularizedDriftEnergy_eq_regularizedHeatEntropy
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {ε : ℝ} (hε : 0 < ε)
    {T : unitInterval} (hT : (T : ℝ) < 1) :
    (1 / 2 * ∫ t in Iic T, ∫ w : (WienerPath ι),
      let y := (heatDensity f t (w t)).toReal
      ‖driftProcess f hf w t‖ ^ 2 * (y / (y + ε)) ∂endpointTilt ι f) =
      (∫ w : (WienerPath ι),
        let y := (heatDensity f T (w T)).toReal + ε
        y * Real.log y ∂wienerMeasure ι) - (1 + ε) * Real.log (1 + ε) := by
  let : IsProbabilityMeasure (endpointTilt ι f) := hf.isProbabilityMeasure_endpointTilt
  let G := fun t : unitInterval => 1 / 2 * ∫ w, regularizedDriftEnergy hf ε w t
    ∂endpointTilt ι f
  have hm := measurable_regularizedDriftEnergy hf ε
  have hG : Measurable G := (hm.stronglyMeasurable.integral_prod_left.measurable).const_mul _
  have hi := integrable_sq_driftProcess_prod hf hT
  have hiG : IntegrableOn G (Iic T) := by
    have hp : Integrable (Function.uncurry (regularizedDriftEnergy hf ε))
        ((endpointTilt ι f).prod (volume.restrict (Iic T))) :=
      hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => by
        change ‖regularizedDriftEnergy hf ε p.1 p.2‖ ≤ ‖driftProcess f hf p.1 p.2‖ ^ 2
        rw [Real.norm_of_nonneg (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).1]
        exact (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).2)
    exact hp.integral_prod_right.const_mul _
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) (T : ℝ)) :
      HasDerivAt (regularizedHeatEntropy f ε) (G (projIcc 0 1 zero_le_one u)) u := by
    let s : unitInterval := ⟨u, ⟨hu.1.le, (hu.2.trans hT).le⟩⟩
    rw [projIcc_of_mem zero_le_one s.2]
    exact hasDerivAt_integral_regularized_heatEntropy_eq_integral_driftProcess
      hf hB hε (t := s) ⟨hu.1, hu.2.trans hT⟩
  have hc : ContinuousOn (regularizedHeatEntropy f ε) (Icc (0 : ℝ) (T : ℝ)) :=
    fun u hu => (continuousAt_regularizedHeatEntropy hf.measurable hB ε
      (hu.2.trans_lt hT)).continuousWithinAt
  have hId := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.2.1 hc hd
    (intervalIntegrable_comp_projIcc hG hiG)
  rw [integral_comp_projIcc hG T, integral_const_mul] at hId
  change _ = regularizedHeatEntropy f ε (T : ℝ) - _ at hId
  have hstart : regularizedHeatEntropy f ε 0 = (1 + ε) * Real.log (1 + ε) := by
    dsimp only [regularizedHeatEntropy]
    have hp : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) :=
      projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
    rw [hp]
    calc
      _ = ∫ _w : (WienerPath ι), (1 + ε) * Real.log (1 + ε) ∂wienerMeasure ι := by
        refine integral_congr_ae ?_
        filter_upwards [hf.ae_heatDensity_zero_eval] with w hw
        rw [hw, ENNReal.toReal_one]
      _ = _ := by simp
  rw [hstart] at hId
  unfold regularizedHeatEntropy at hId
  rw [projIcc_of_mem zero_le_one T.2] at hId
  exact hId

private theorem tendsto_integral_regularizedDriftEnergy {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) {T : unitInterval} (hT : (T : ℝ) < 1) :
    Tendsto (fun ε => ∫ t in Iic T, ∫ w : (WienerPath ι), regularizedDriftEnergy hf ε w t
      ∂endpointTilt ι f) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Iic T, ∫ w : (WienerPath ι), ‖driftProcess f hf w t‖ ^ 2 ∂endpointTilt ι f)) := by
  let P := endpointTilt ι f
  let : IsProbabilityMeasure P := hf.isProbabilityMeasure_endpointTilt
  let μ := P.prod (volume.restrict (Iic T))
  have hi : Integrable (fun p : (WienerPath ι) × unitInterval => ‖driftProcess f hf p.1 p.2‖ ^ 2) μ :=
    integrable_sq_driftProcess_prod hf hT
  have hint (ε : ℝ) (hε : 0 < ε) :
      Integrable (Function.uncurry (regularizedDriftEnergy hf ε)) μ :=
    hi.mono' (measurable_regularizedDriftEnergy hf ε).aestronglyMeasurable
      (ae_of_all _ fun p => by
        change ‖regularizedDriftEnergy hf ε p.1 p.2‖ ≤ ‖driftProcess f hf p.1 p.2‖ ^ 2
        rw [Real.norm_of_nonneg (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).1]
        exact (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).2)
  have lim :
      Tendsto (fun ε => ∫ p : (WienerPath ι) × unitInterval, regularizedDriftEnergy hf ε p.1 p.2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : (WienerPath ι) × unitInterval, ‖driftProcess f hf p.1 p.2‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun ε =>
      (measurable_regularizedDriftEnergy hf ε).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_of_nonneg (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).1]
      exact (regularizedDriftEnergy_nonneg_le hf hε p.1 p.2).2
    · refine ae_of_all _ fun p => ?_
      by_cases ht : p.2 ∈ Ioo (0 : unitInterval) 1
      · let y := (heatDensity f p.2 (p.1 p.2)).toReal
        have hy : 0 < y := toReal_heatDensity_pos hf ht _
        have hc : ContinuousAt (fun ε : ℝ => y / (y + ε)) 0 :=
          continuousAt_const.div (continuous_const.add continuous_id).continuousAt
            (by simpa only [add_zero] using hy.ne')
        have hc' : ContinuousAt (fun ε => regularizedDriftEnergy hf ε p.1 p.2) 0 := by
          change ContinuousAt ((fun _ : ℝ => ‖driftProcess f hf p.1 p.2‖ ^ 2) *
            (fun ε => y / (y + ε))) 0
          exact continuousAt_const.mul hc
        have hz : regularizedDriftEnergy hf 0 p.1 p.2 =
            ‖driftProcess f hf p.1 p.2‖ ^ 2 := by
          change ‖driftProcess f hf p.1 p.2‖ ^ 2 * (y / (y + 0)) = _
          rw [add_zero, div_self hy.ne', mul_one]
        rw [← hz]
        exact hc'.mono_left nhdsWithin_le_nhds
      · simp only [regularizedDriftEnergy, driftProcess, dite_eq_right ht, norm_zero, zero_pow
          (by norm_num : (2 : ℕ) ≠ 0), zero_mul, tendsto_const_nhds]
  have hiEq :
      (∫ p : (WienerPath ι) × unitInterval, ‖driftProcess f hf p.1 p.2‖ ^ 2 ∂μ) =
        ∫ t in Iic T, ∫ w : (WienerPath ι), ‖driftProcess f hf w t‖ ^ 2 ∂P :=
    integral_prod_symm _ hi
  rw [hiEq] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_prod_symm _ (hint ε hε)

private theorem continuousAt_regularizedHeatEntropy_epsilon {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : Measurable f) {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞))
    (T : unitInterval) :
    ContinuousAt (fun ε => regularizedHeatEntropy f ε (T : ℝ)) 0 := by
  have hp : projIcc 0 1 zero_le_one (T : ℝ) = T := projIcc_of_mem zero_le_one T.2
  simp only [regularizedHeatEntropy, hp]
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc (a := (-1 : ℝ)) (b := (B : ℝ) + 1)) Real.continuous_mul_log.continuousOn
  have hm : Measurable (fun w : (WienerPath ι) => (heatDensity f T (w T)).toReal) :=
    ((measurable_heatDensity_right hf T).comp (continuous_eval_const T).measurable).ennreal_toReal
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact .of_forall fun ε => (Real.continuous_mul_log.measurable.comp
      (hm.add_const ε)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with ε hε
    exact ae_of_all _ fun w => hC _ ⟨by
      have h0 : 0 ≤ (heatDensity f T (w T)).toReal := ENNReal.toReal_nonneg
      linarith only [hε.1, h0],
      add_le_add (toReal_heatDensity_le_bound hB T (w T)) hε.2.le⟩
  · exact ae_of_all _ fun w => Real.continuous_mul_log.continuousAt.comp
      ((continuous_const.add continuous_id).continuousAt :
        ContinuousAt (fun ε : ℝ => (heatDensity f T (w T)).toReal + ε) 0)

/-- On `[0,T]` below the terminal time, half of the drift energy of a bounded endpoint
density is the entropy of its time-`T` density process relative to Wiener measure. -/
theorem lintegral_lintegral_sq_driftProcess_Iic_eq_entropy_of_bounded
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {T : unitInterval} (hT : (T : ℝ) < 1) :
    (∫⁻ w : (WienerPath ι), ∫⁻ t in Iic T, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
      ∂volume ∂endpointTilt ι f) =
      ENNReal.ofReal (2 * ∫ w : (WienerPath ι),
        let y := (heatDensity f T (w T)).toReal
        y * Real.log y ∂wienerMeasure ι) := by
  let P := endpointTilt ι f
  let : IsProbabilityMeasure P := hf.isProbabilityMeasure_endpointTilt
  let μ := P.prod (volume.restrict (Iic T))
  let J := fun ε => 1 / 2 * ∫ t in Iic T, ∫ w : (WienerPath ι), regularizedDriftEnergy hf ε w t ∂P
  let K := fun ε => regularizedHeatEntropy f ε (T : ℝ) - (1 + ε) * Real.log (1 + ε)
  have hEq : J =ᶠ[𝓝[>] (0 : ℝ)] K := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [J, K, regularizedHeatEntropy]
    rw [projIcc_of_mem zero_le_one T.2]
    exact integral_regularizedDriftEnergy_eq_regularizedHeatEntropy hf hB hε hT
  have h₁ := (tendsto_integral_regularizedDriftEnergy hf hT).const_mul (1 / 2 : ℝ)
  have hK : ContinuousAt K 0 := by
    exact (continuousAt_regularizedHeatEntropy_epsilon hf.measurable hB T).sub
      (Real.continuous_mul_log.continuousAt.comp
        ((continuous_const.add continuous_id).continuousAt :
          ContinuousAt (fun ε : ℝ => 1 + ε) 0))
  have h₂ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 (regularizedHeatEntropy f 0 (T : ℝ))) := by
    have hK' : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 (K 0)) := hK.mono_left nhdsWithin_le_nhds
    simpa only [K, add_zero, Real.log_one, mul_zero, sub_zero] using hK'.congr' hEq.symm
  have h := tendsto_nhds_unique h₁ h₂
  have hi : Integrable (fun p : (WienerPath ι) × unitInterval => ‖driftProcess f hf p.1 p.2‖ ^ 2) μ :=
    integrable_sq_driftProcess_prod hf hT
  rw [← integral_prod_symm _ hi] at h
  have hre : (∫ p : (WienerPath ι) × unitInterval, ‖driftProcess f hf p.1 p.2‖ ^ 2 ∂μ) =
      2 * regularizedHeatEntropy f 0 (T : ℝ) := by linarith only [h]
  have hKeq : regularizedHeatEntropy f 0 (T : ℝ) =
      ∫ w : (WienerPath ι), (heatDensity f T (w T)).toReal * Real.log (heatDensity f T (w T)).toReal
        ∂wienerMeasure ι := by
    simp only [regularizedHeatEntropy, projIcc_of_mem zero_le_one T.2, add_zero]
  rw [← hKeq]
  rw [← hre, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    lintegral_prod _ ((measurable_driftProcess hf).norm.pow_const 2).ennreal_ofReal.aemeasurable]

end QD.FollmerDrift.Follmer
