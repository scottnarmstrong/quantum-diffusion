module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftProcess
public import QD.Proofs.FollmerDrift.BridgeLiftDriftMoments
public import QD.Proofs.FollmerDrift.FollmerHeatEquation
import QD.Proofs.FollmerDrift.FollmerBridgeMoment
import QD.Proofs.FollmerDrift.BridgeLiftDriftContinuity
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Approximation of preterminal drift energy

The reference density compensates the denominator of the heat drift in its squared energy.
Truncated endpoint densities inherit one integrable bound from the original endpoint.

## Main results

* `tendsto_toReal_heatDensity_and_heatDrift`: pointwise limits of density and drift.
* `tendsto_lintegral_lintegral_sq_driftProcess_Iic_of_dominated`: window energies converge.
* `tendstoLocallyUniformly_heatDensity_gradient_heatDrift`: locally uniform interior limits.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open QD.FollmerDrift.Endpoint QD.FollmerDrift.Wiener QD.FollmerDrift.BridgeLift
open scoped ENNReal NNReal Topology

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


private noncomputable def referenceEnergyDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (p : (WienerPath ι) × unitInterval) : ℝ≥0∞ :=
  heatDensity f p.2 (p.1 p.2) * ENNReal.ofReal (‖driftProcess f hf p.1 p.2‖ ^ 2)

private theorem measurable_referenceEnergyDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) :
    Measurable (referenceEnergyDensity hf) :=
  ((measurable_heatDensity hf.measurable).comp (measurable_snd.prodMk (by fun_prop))).mul
    ((measurable_driftProcess hf).norm.pow_const 2).ennreal_ofReal

private theorem lintegral_sq_driftProcess_eq_reference {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) :
    (∫⁻ w : (WienerPath ι), ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2) ∂endpointTilt ι f) =
      ∫⁻ w : (WienerPath ι), referenceEnergyDensity hf (w, t) ∂wienerMeasure ι := by
  let m := wienerFiltration ι t
  let H := fun w : (WienerPath ι) => heatDensity f t (w t)
  let G := fun w : (WienerPath ι) => ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
  have hH : Measurable[m] H := measurable_heatDensity_eval hf.measurable t
  have hG : Measurable[m] G := by
    let _ : MeasurableSpace (WienerPath ι) := m
    have hβ : Measurable (fun w : (WienerPath ι) => driftProcess f hf w t) :=
      ((isStronglyProgressive_driftProcess hf).stronglyAdapted t).measurable
    exact (hβ.norm.pow_const 2).ennreal_ofReal
  have hm := (wienerFiltration ι).le t
  rw [← lintegral_trim hm hG, trim_endpointTilt_eq_withDensity hf.measurable t]
  let _ : MeasurableSpace (WienerPath ι) := m
  rw [lintegral_withDensity_eq_lintegral_mul _ hH hG, lintegral_trim hm (hH.mul hG)]
  rfl

private theorem lintegral_lintegral_sq_driftProcess_Iic_eq_integral_reference
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) (T : unitInterval) :
    (∫⁻ w : (WienerPath ι), ∫⁻ t in Iic T, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
      ∂volume ∂endpointTilt ι f) =
      ∫⁻ p : (WienerPath ι) × unitInterval, referenceEnergyDensity hf p
        ∂((wienerMeasure ι).prod (volume.restrict (Iic T))) := by
  let : IsProbabilityMeasure (endpointTilt ι f) := hf.isProbabilityMeasure_endpointTilt
  have hm := ((measurable_driftProcess hf).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable,
    lintegral_prod_symm _ (measurable_referenceEnergyDensity hf).aemeasurable]
  exact lintegral_congr (lintegral_sq_driftProcess_eq_reference hf)

private noncomputable def referenceSecondMoment (f : (EuclideanSpace ℝ ι) → ℝ≥0∞)
    (p : (WienerPath ι) × unitInterval) : ℝ≥0∞ :=
  let v := 1 - (p.2 : ℝ)
  ENNReal.ofReal (v⁻¹ ^ 2) * ∫⁻ z : (EuclideanSpace ℝ ι),
    f (p.1 p.2 + Real.sqrt v • z) * ENNReal.ofReal (‖Real.sqrt v • z‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ ι)

private theorem measurable_referenceSecondMoment {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (referenceSecondMoment f : (WienerPath ι) × unitInterval → ℝ≥0∞) := by
  let v := fun p : (WienerPath ι) × unitInterval => 1 - (p.2 : ℝ)
  have hv : Measurable v := measurable_const.sub (measurable_subtype_coe.comp measurable_snd)
  have hValue : Measurable (fun p : (WienerPath ι) × unitInterval => p.1 p.2) := by fun_prop
  have haux : Measurable (fun p : ((WienerPath ι) × unitInterval) × (EuclideanSpace ℝ ι) => Real.sqrt (v p.1) • p.2) :=
    (Real.continuous_sqrt.measurable.comp (hv.comp measurable_fst)).smul measurable_snd
  exact (hv.inv.pow_const 2).ennreal_ofReal.mul
    (((hf.comp ((hValue.comp measurable_fst).add haux)).mul
      ((haux.norm.pow_const 2).ennreal_ofReal)).lintegral_prod_right')

private theorem referenceSecondMoment_eq {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (w : (WienerPath ι)) (t : unitInterval) :
    referenceSecondMoment f (w, t) =
      ENNReal.ofReal ((1 - (t : ℝ))⁻¹ ^ 2) *
        ∫⁻ z, f (w t + z) * ENNReal.ofReal (‖z‖ ^ 2)
          ∂gaussianVec ι (Real.toNNReal (1 - (t : ℝ))) := by
  have hm : Measurable (fun z : (EuclideanSpace ℝ ι) => f (w t + z) * ENNReal.ofReal (‖z‖ ^ 2)) :=
    (hf.comp (measurable_const_add (w t))).mul (measurable_norm.pow_const 2).ennreal_ofReal
  rw [QD.FollmerDrift.Endpoint.gaussianVec_eq_map_smul, lintegral_map hm (measurable_const_smul _)]
  simp only [referenceSecondMoment, Real.coe_toNNReal _ (sub_nonneg.2 t.2.2)]

private theorem referenceEnergyDensity_le {f g : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (hg : IsEndpointDensity g) {C : ℝ≥0∞} (hC : ∀ z, g z ≤ C * f z) (p : (WienerPath ι) × unitInterval) :
    referenceEnergyDensity hg p ≤ C * referenceSecondMoment f p := by
  obtain ⟨w, t⟩ := p
  by_cases ht : t ∈ Ioo (0 : unitInterval) 1
  · change heatDensity g t (w t) * ENNReal.ofReal (‖driftProcess g hg w t‖ ^ 2) ≤ _
    rw [driftProcess_of_mem hg w ht, referenceSecondMoment_eq hf.measurable]
    refine (heatDensity_mul_norm_sq_heatDrift_le hg ht (w t)).trans ?_
    have hm : Measurable (fun z : (EuclideanSpace ℝ ι) => f (w t + z) * ENNReal.ofReal (‖z‖ ^ 2)) :=
      (hf.measurable.comp (measurable_const_add (w t))).mul
        (measurable_norm.pow_const 2).ennreal_ofReal
    rw [mul_left_comm C, ← lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (lintegral_mono fun z => by rw [← mul_assoc]; gcongr; exact hC _)
  · simp only [referenceEnergyDensity, driftProcess, dite_eq_right ht, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, mul_zero]
    exact bot_le

private theorem lintegral_referenceSecondMoment_eq {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) :
    (∫⁻ w : (WienerPath ι), referenceSecondMoment f (w, t) ∂wienerMeasure ι) =
      ENNReal.ofReal ((1 - (t : ℝ))⁻¹ ^ 2) *
        ∫⁻ w : (WienerPath ι), ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂endpointTilt ι f := by
  let N := gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))
  let F := fun p : (EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι) => f (p.1 + p.2) * ENNReal.ofReal (‖p.2‖ ^ 2)
  have hF : Measurable F := (hf.measurable.comp (measurable_fst.add measurable_snd)).mul
    (measurable_snd.norm.pow_const 2).ennreal_ofReal
  have hm : Measurable (fun w : (WienerPath ι) => ∫⁻ z, F (w t, z) ∂N) :=
    hF.lintegral_prod_right'.comp (continuous_eval_const t).measurable
  simp_rw [referenceSecondMoment_eq hf.measurable]
  change (∫⁻ w : (WienerPath ι), ENNReal.ofReal ((1 - (t : ℝ))⁻¹ ^ 2) * ∫⁻ z, F (w t, z) ∂N
    ∂wienerMeasure ι) = _
  have hSub : Measurable (fun w : (WienerPath ι) => w 1 - w t) :=
    (continuous_eval_const (1 : unitInterval)).measurable.sub (continuous_eval_const t).measurable
  rw [lintegral_const_mul _ hm,
    lintegral_endpointTilt hf.measurable (hSub.norm.pow_const 2).ennreal_ofReal]
  have hp := setLIntegral_eval_increment_eq t hF
    (@MeasurableSet.univ _ (wienerFiltration ι t))
  simp only [Measure.restrict_univ, F] at hp
  rw [← hp]
  congr 1
  exact lintegral_congr fun w => by rw [add_sub_cancel]

private theorem lintegral_referenceSecondMoment_lt_top {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    {T : unitInterval} (hT : (T : ℝ) < 1) :
    (∫⁻ p : (WienerPath ι) × unitInterval, referenceSecondMoment f p
      ∂((wienerMeasure ι).prod (volume.restrict (Iic T)))) < ⊤ := by
  let M := ∫⁻ w : (WienerPath ι), ENNReal.ofReal (‖w 1‖ ^ 2) ∂endpointTilt ι f
  let C := M + ENNReal.ofReal ((Fintype.card ι : ℝ) * ((T : ℝ) / (1 - (T : ℝ))))
  have hC : C < ⊤ := ENNReal.add_lt_top.2
    ⟨lintegral_norm_sq_endpointTilt_lt_top hf, ENNReal.ofReal_lt_top⟩
  rw [lintegral_prod_symm _ (measurable_referenceSecondMoment hf.measurable).aemeasurable]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Iic (g := fun _ => C) fun t ht => ?_) ?_
  · rw [lintegral_referenceSecondMoment_eq hf, lintegral_norm_sq_sub_eval_eq hf t]
    have htT : (t : ℝ) ≤ T := ht
    have hv : 0 < 1 - (t : ℝ) := sub_pos.2 (htT.trans_lt hT)
    have hvT : 0 < 1 - (T : ℝ) := sub_pos.2 hT
    rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have e₁ : (1 - (t : ℝ))⁻¹ ^ 2 * (1 - (t : ℝ)) ^ 2 = 1 := by field_simp
    have e₂ : (1 - (t : ℝ))⁻¹ ^ 2 *
        ((Fintype.card ι : ℝ) * ((t : ℝ) * (1 - (t : ℝ)))) =
        (Fintype.card ι : ℝ) * ((t : ℝ) / (1 - (t : ℝ))) := by field_simp
    rw [e₁, e₂, ENNReal.ofReal_one, one_mul]
    have hq : (t : ℝ) / (1 - (t : ℝ)) ≤ (T : ℝ) / (1 - (T : ℝ)) := by
      rw [div_le_div_iff₀ hv hvT]
      nlinarith only [htT]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by gcongr))
  · rw [setLIntegral_const, unitInterval.volume_Iic]
    exact ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top

/-- Dominated pointwise convergence of endpoint densities gives convergence of both the real
heat density and its logarithmic drift at every interior point. -/
theorem tendsto_toReal_heatDensity_and_heatDrift
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) (w : (EuclideanSpace ℝ ι)) :
    Tendsto (fun n => (heatDensity (g n) t w).toReal) atTop
      (𝓝 (heatDensity f t w).toReal) ∧
      Tendsto (fun n => heatDrift (g n) (hg n) t ht w) atTop
        (𝓝 (heatDrift f hf t ht w)) := by
  let v := 1 - (t : ℝ)
  let N := gaussianVec ι (Real.toNNReal v)
  have hm : Measurable (fun z => f (w + z)) := hf.measurable.comp (measurable_const_add w)
  have hmg (n : ℕ) : Measurable (fun z => g n (w + z)) :=
    (hg n).measurable.comp (measurable_const_add w)
  have hfin : (∫⁻ z, f (w + z) ∂N) ≠ ⊤ := heatDensity_ne_top hf ht w
  have hFfin := ae_lt_top hm hfin
  have hUpper (n : ℕ) : ∀ᵐ z ∂N, (g n (w + z)).toReal ≤ C.toReal * (f (w + z)).toReal := by
    filter_upwards [hFfin] with z hz
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hz.ne) (hDom n (w + z))
  have hRealLim : ∀ᵐ z ∂N,
      Tendsto (fun n => (g n (w + z)).toReal) atTop (𝓝 (f (w + z)).toReal) := by
    filter_upwards [hFfin] with z hz
    exact (ENNReal.tendsto_toReal hz.ne).comp (hlim (w + z))
  have hHeat : Tendsto (fun n => (heatDensity (g n) t w).toReal) atTop
      (𝓝 (heatDensity f t w).toReal) := by
    simp_rw [← integral_toReal_shift_heatDensity (hg _) ht w,
      ← integral_toReal_shift_heatDensity hf ht w]
    refine tendsto_integral_of_dominated_convergence (fun z => C.toReal * (f (w + z)).toReal)
      (fun n => (hmg n).ennreal_toReal.aestronglyMeasurable)
      ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).const_mul _) ?_ hRealLim
    exact fun n => (hUpper n).mono fun _ h => (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm ▸ h
  have ht' := mem_unitInterval_Ioo_iff.mp ht
  have hGi := integrable_heatGradient_integrand hf.measurable
    (lintegral_ne_top_of_isEndpointDensity hf) ht'.1 ht'.2 w
  have hG : Tendsto (fun n => ∫ z, (g n (w + z)).toReal • z ∂N) atTop
      (𝓝 (∫ z, (f (w + z)).toReal • z ∂N)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => C.toReal * ‖(f (w + z)).toReal • z‖)
      (fun n => ((hmg n).ennreal_toReal.smul measurable_id).aestronglyMeasurable)
      (hGi.norm.const_mul _) ?_ ?_
    · intro n
      filter_upwards [hUpper n] with z hz
      simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg z)
    · exact hRealLim.mono fun z hz => hz.smul tendsto_const_nhds
  have hInv := hHeat.inv₀ (toReal_heatDensity_pos hf ht w).ne'
  exact ⟨hHeat, hInv.smul (tendsto_const_nhds.smul hG)⟩

private theorem tendsto_referenceEnergyDensity
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    (p : (WienerPath ι) × unitInterval) :
    Tendsto (fun n => referenceEnergyDensity (hg n) p) atTop (𝓝 (referenceEnergyDensity hf p)) := by
  obtain ⟨w, t⟩ := p
  by_cases ht : t ∈ Ioo (0 : unitInterval) 1
  · obtain ⟨hH, hβ⟩ := tendsto_toReal_heatDensity_and_heatDrift hf hg hC hDom hlim ht (w t)
    have heq {q : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hq : IsEndpointDensity q) :
        referenceEnergyDensity hq (w, t) =
          ENNReal.ofReal ((heatDensity q t (w t)).toReal * ‖heatDrift q hq t ht (w t)‖ ^ 2) := by
      unfold referenceEnergyDensity
      rw [driftProcess_of_mem hq w ht, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (heatDensity_ne_top hq ht (w t))]
    simp_rw [heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hH.mul (hβ.norm.pow 2))
  · simp only [referenceEnergyDensity, driftProcess, dite_eq_right ht, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, mul_zero, tendsto_const_nhds]

/-- The finite-window energies of dominated, pointwise convergent endpoint approximations
converge to the finite-window energy of the original endpoint. -/
theorem tendsto_lintegral_lintegral_sq_driftProcess_Iic_of_dominated
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    {T : unitInterval} (hT : (T : ℝ) < 1) :
    Tendsto (fun n => ∫⁻ w : (WienerPath ι), ∫⁻ t in Iic T,
      ENNReal.ofReal (‖driftProcess (g n) (hg n) w t‖ ^ 2) ∂volume ∂endpointTilt ι (g n)) atTop
      (𝓝 (∫⁻ w : (WienerPath ι), ∫⁻ t in Iic T,
        ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2) ∂volume ∂endpointTilt ι f)) := by
  simp_rw [lintegral_lintegral_sq_driftProcess_Iic_eq_integral_reference]
  refine tendsto_lintegral_of_dominated_convergence (fun p => C * referenceSecondMoment f p)
    (fun n => measurable_referenceEnergyDensity (hg n)) (fun n => ae_of_all _
      (referenceEnergyDensity_le hf (hg n) (hDom n))) ?_
    (ae_of_all _ (tendsto_referenceEnergyDensity hf hg hC hDom hlim))
  rw [lintegral_const_mul _ (measurable_referenceSecondMoment hf.measurable)]
  exact ENNReal.mul_ne_top hC (lintegral_referenceSecondMoment_lt_top hf hT).ne


private theorem gradient_eq_heatDensity_smul_heatDrift
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) :
    gradient (fun y => (heatDensity f p.1 y).toReal) p.2 =
      (heatDensity f p.1 p.2).toReal • heatDrift f hf p.1 p.1.2 p.2 := by
  rw [toReal_heatDensity_smul_heatDrift hf p.1.2]
  exact gradient_toReal_heatDensity hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)
    p.1.2.1 p.1.2.2 p.2

/-- Dominated endpoint approximations converge locally uniformly in the heat density,
heat gradient, and logarithmic drift on the open time interval times Euclidean space.
In particular the convergence is uniform on compact subsets there. -/
theorem tendstoLocallyUniformly_heatDensity_gradient_heatDrift
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    TendstoLocallyUniformly (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => (heatDensity (g n) p.1 p.2).toReal)
      (fun p => (heatDensity f p.1 p.2).toReal) atTop ∧
    TendstoLocallyUniformly (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) =>
      gradient (fun y => (heatDensity (g n) p.1 y).toReal) p.2)
      (fun p => gradient (fun y => (heatDensity f p.1 y).toReal) p.2) atTop ∧
    TendstoLocallyUniformly (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => heatDrift (g n) (hg n) p.1 p.1.2 p.2)
      (fun p => heatDrift f hf p.1 p.1.2 p.2) atTop := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hfMass := lintegral_ne_top_of_isEndpointDensity hf
  have hfInt := integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable hfMass
  have hL1 : Tendsto (fun n => ∫ z, ‖(g n z).toReal - (f z).toReal‖ ∂γ) atTop (𝓝 0) := by
    have hzero : (∫ _ : (EuclideanSpace ℝ ι), (0 : ℝ) ∂γ) = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun z => (C.toReal + 1) * (f z).toReal)
      (fun n => ((hg n).measurable.ennreal_toReal.sub
        hf.measurable.ennreal_toReal).norm.aestronglyMeasurable) (hfInt.const_mul _) ?_ ?_
    · intro n
      filter_upwards [ae_lt_top hf.measurable hfMass] with z hz
      rw [Real.norm_of_nonneg (norm_nonneg _), add_mul, one_mul]
      have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hz.ne) (hDom n z)
      rw [ENNReal.toReal_mul] at hle
      exact (norm_sub_le _ _).trans (by
        simp only [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact add_le_add_left hle _)
    · filter_upwards [ae_lt_top hf.measurable hfMass] with z hz
      have hzlim := ((ENNReal.tendsto_toReal hz.ne).comp (hlim z)).sub
        (tendsto_const_nhds (x := (f z).toReal))
      simpa only [Function.comp_apply, sub_self, norm_zero] using hzlim.norm
  obtain ⟨hH, hD⟩ := tendstoLocallyUniformly_toReal_heatDensity_and_fderiv hf.measurable hfMass
    (fun n => (hg n).measurable) (fun n => lintegral_ne_top_of_isEndpointDensity (hg n)) hL1
  have hGrad : TendstoLocallyUniformly (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) =>
      gradient (fun y => (heatDensity (g n) p.1 y).toReal) p.2)
      (fun p => gradient (fun y => (heatDensity f p.1 y).toReal) p.2) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at hD ⊢
    intro ε hε p
    obtain ⟨U, hU, h⟩ := hD ε hε p
    refine ⟨U, hU, h.mono fun n hn q hq => ?_⟩
    simpa only [gradient, (toDual ℝ (EuclideanSpace ℝ ι)).symm.isometry.dist_eq] using hn q hq
  refine ⟨hH, hGrad, ?_⟩
  let H := fun p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => (heatDensity f p.1 p.2).toReal
  have hCont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro p
    have hp : Continuous (fun q : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => ((q.1 : unitInterval), q.2)) := by fun_prop
    exact ContinuousAt.comp (x := p)
      (f := fun q : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => ((q.1 : unitInterval), q.2))
      (continuousAt_toReal_heatDensity hf.measurable hfMass ⟨p.1.2.1, p.1.2.2⟩)
      hp.continuousAt
  have hPos (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) : H p ≠ 0 := (toReal_heatDensity_pos hf p.1.2 p.2).ne'
  have hContGrad : Continuous (fun p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) =>
      gradient (fun y => (heatDensity f p.1 y).toReal) p.2) := by
    simp_rw [gradient_eq_heatDensity_smul_heatDrift hf]
    exact hCont.smul (continuous_heatDrift hf)
  have hInv := hH.inv₀ hCont hPos
  have h := hInv.smul₀ hGrad (hCont.inv₀ hPos) hContGrad
  have hβ {F : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hF : IsEndpointDensity F) (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) :
      (heatDensity F p.1 p.2).toReal⁻¹ •
          gradient (fun y => (heatDensity F p.1 y).toReal) p.2 =
        heatDrift F hF p.1 p.1.2 p.2 := by
    rw [gradient_eq_heatDensity_smul_heatDrift hF, inv_smul_smul₀
      (toReal_heatDensity_pos hF p.1.2 p.2).ne']
  have hgEq :
      ((fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => (heatDensity (g n) p.1 p.2).toReal)⁻¹ •
        (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => gradient (fun y => (heatDensity (g n) p.1 y).toReal) p.2)) =
        fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => heatDrift (g n) (hg n) p.1 p.1.2 p.2 :=
    funext fun n => funext (hβ (hg n))
  have hfEq :
      ((fun p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => (heatDensity f p.1 p.2).toReal)⁻¹ •
        (fun p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => gradient (fun y => (heatDensity f p.1 y).toReal) p.2)) =
        fun p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => heatDrift f hf p.1 p.1.2 p.2 :=
    funext (hβ hf)
  rw [hgEq, hfEq] at h
  exact h

end QD.FollmerDrift.Follmer
