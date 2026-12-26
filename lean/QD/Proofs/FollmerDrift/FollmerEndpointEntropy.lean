module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatDensity
public import QD.Proofs.FollmerDrift.BridgeLiftProcess
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Terminal limits for endpoint entropy and drift energy

The conditional density at times increasing to one converges to the endpoint density. The
increasing finite-window energies converge to the full energy.

## Main results

* `ae_tendsto_and_tendsto_eLpNorm_toReal_heatDensity_eval`: a.s. and `L¹` terminal limits.
* `klDiv_withDensity_stdGaussian_eq_integral_endpoint_mul_log`: KL as `(EuclideanSpace ℝ ι)[f(W₁) log f(W₁)]`.
* `tendsto_lintegral_lintegral_sq_driftProcess_Iic`: window energies tend to the energy.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift
open QD.FollmerDrift.Wiener
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- Interior times can be chosen strictly increasing to the terminal time. -/
theorem exists_strictMono_tendsto_one_unitInterval :
    ∃ seq : ℕ → unitInterval, StrictMono seq ∧
      (∀ n, (seq n : ℝ) ∈ Ioo 0 1) ∧ Tendsto seq atTop (𝓝 1) := by
  obtain ⟨u, hu, hmem, hlim⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 by norm_num)
  let seq := fun n => (⟨u n, Ioo_subset_Icc_self (hmem n)⟩ : unitInterval)
  exact ⟨seq, hu, hmem, tendsto_subtype_rng.2 hlim⟩

/-- Almost-sure and L¹ terminal convergence of the real heat density along an increasing sequence
of times that converges to one. The increasing observation sigma fields see the endpoint,
since a continuous path's endpoint is the limit of its observations at those times. -/
theorem ae_tendsto_and_tendsto_eLpNorm_toReal_heatDensity_eval
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    {seq : ℕ → unitInterval} (hmono : Monotone seq) (hlim : Tendsto seq atTop (𝓝 1)) :
    (∀ᵐ w : (WienerPath ι) ∂wienerMeasure ι,
      Tendsto (fun n => (heatDensity f (seq n) (w (seq n))).toReal)
        atTop (𝓝 ((f (w 1)).toReal))) ∧
    Tendsto (fun n => eLpNorm (fun w : (WienerPath ι) =>
      (heatDensity f (seq n) (w (seq n))).toReal - (f (w 1)).toReal) 1 (wienerMeasure ι))
      atTop (𝓝 0) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (WienerPath ι)) :=
    ⟨fun n => wienerFiltration ι (seq n), fun _ _ h => (wienerFiltration ι).mono (hmono h),
      fun n => (wienerFiltration ι).le (seq n)⟩
  have heval : Measurable[⨆ n, ℱ n] (fun w : (WienerPath ι) => w 1) := by
    let _ : MeasurableSpace (WienerPath ι) := ⨆ n, ℱ n
    refine measurable_of_tendsto_metrizable (f := fun n (w : (WienerPath ι)) => w (seq n)) ?_ ?_
    · exact fun n => (measurable_eval_wienerFiltration (ι := ι) (s := seq n) le_rfl).mono
        (le_iSup (fun n => ℱ n) n) le_rfl
    · exact tendsto_pi_nhds.mpr fun w => w.continuous.continuousAt.tendsto.comp hlim
  have hmeas : @StronglyMeasurable _ _ _ (⨆ n, ℱ n) (fun w : (WienerPath ι) => (f (w 1)).toReal) := by
    let _ : MeasurableSpace (WienerPath ι) := ⨆ n, ℱ n
    exact (hf.comp heval).ennreal_toReal.stronglyMeasurable
  have hi : Integrable (fun w : (WienerPath ι) => (f (w 1)).toReal) (wienerMeasure ι) :=
    integrable_toReal_of_lintegral_ne_top (hf.comp measurable_eval_one).aemeasurable
      (by rwa [lintegral_eval_one_wienerMeasure hf])
  have hce := hi.tendsto_ae_condExp hmeas
  have heq n := condExp_endpoint_eq_heatDensity hf hfin (seq n)
  constructor
  · filter_upwards [hce, ae_all_iff.2 heq] with w hw hwEq
    exact hw.congr hwEq
  · refine (hi.tendsto_eLpNorm_condExp hmeas).congr (fun n => eLpNorm_congr_ae ?_)
    filter_upwards [heq n] with w hw
    exact sub_left_inj.mpr hw

/-- Almost-sure terminal convergence of the real heat density. -/
theorem ae_tendsto_toReal_heatDensity_eval {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    {seq : ℕ → unitInterval} (hmono : Monotone seq) (hlim : Tendsto seq atTop (𝓝 1)) :
    ∀ᵐ w : (WienerPath ι) ∂wienerMeasure ι, Tendsto (fun n => (heatDensity f (seq n) (w (seq n))).toReal)
      atTop (𝓝 ((f (w 1)).toReal)) :=
  (ae_tendsto_and_tendsto_eLpNorm_toReal_heatDensity_eval hf hfin hmono hlim).1

private theorem iSup_setLIntegral_Iic {q : unitInterval → ℝ≥0∞} (hmq : Measurable q)
    (hq : q 1 = 0) {seq : ℕ → unitInterval} (hmono : Monotone seq)
    (hlim : Tendsto seq atTop (𝓝 1)) :
    (⨆ n, ∫⁻ t in Iic (seq n), q t) = ∫⁻ t, q t := by
  have hfun (t : unitInterval) : (⨆ n, (Iic (seq n)).indicator q t) = q t := by
    by_cases ht : t = 1
    · subst t
      simp [Set.indicator_apply, hq]
    · have hlt : t < (1 : unitInterval) := lt_of_le_of_ne t.2.2 ht
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
      exact le_antisymm (iSup_le fun _ => (indicator_le_self' (fun _ _ => bot_le)) t) (by
        have hi := le_iSup (fun k => (Iic (seq k)).indicator q t) n
        rwa [indicator_of_mem (mem_Iic.2 hn.le)] at hi)
  simp_rw [← lintegral_indicator measurableSet_Iic]
  have hmono' : Monotone (fun n => (Iic (seq n)).indicator q) :=
    fun _ _ h => indicator_le_indicator_of_subset (Iic_subset_Iic.2 (hmono h)) (fun _ => bot_le)
  rw [← lintegral_iSup (fun _ => hmq.indicator measurableSet_Iic) hmono']
  exact lintegral_congr hfun

private theorem tendsto_lintegral_windows {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q : X × unitInterval → ℝ≥0∞} (hm : Measurable q) (hz : ∀ x, q (x, 1) = 0)
    {seq : ℕ → unitInterval} (hmono : Monotone seq) (hlim : Tendsto seq atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ x, ∫⁻ t in Iic (seq n), q (x, t) ∂volume ∂μ) atTop
      (𝓝 (∫⁻ x, ∫⁻ t, q (x, t) ∂volume ∂μ)) := by
  let F := fun n x => ∫⁻ t in Iic (seq n), q (x, t) ∂volume
  have hF (n : ℕ) : Measurable (F n) := hm.lintegral_prod_right'
  have hMono : Monotone F := fun _ _ h _ =>
    lintegral_mono' (Measure.restrict_mono (Iic_subset_Iic.2 (hmono h)) le_rfl) le_rfl
  have hsup (x : X) : (⨆ n, F n x) = ∫⁻ t, q (x, t) ∂volume :=
    iSup_setLIntegral_Iic (hm.comp (measurable_prodMk_left (x := x) (β := unitInterval)))
      (hz x) hmono hlim
  rw [← lintegral_congr hsup, lintegral_iSup hF hMono]
  exact tendsto_atTop_iSup fun _ _ h => lintegral_mono (hMono h)

/-- The finite-window drift energies increase to the full energy along any increasing
sequence of windows that reaches time one in the limit. This uses the zero value of the drift
process at the terminal point. -/
theorem tendsto_lintegral_lintegral_sq_driftProcess_Iic {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) {seq : ℕ → unitInterval}
    (hmono : Monotone seq) (hlim : Tendsto seq atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ w : (WienerPath ι), ∫⁻ t in Iic (seq n),
      ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2) ∂volume ∂endpointTilt ι f) atTop
      (𝓝 (∫⁻ w : (WienerPath ι), ∫⁻ t, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
        ∂volume ∂endpointTilt ι f)) := by
  have hm : Measurable (fun p : (WienerPath ι) × unitInterval =>
      ENNReal.ofReal (‖driftProcess f hf p.1 p.2‖ ^ 2)) :=
    ((measurable_driftProcess hf).norm.pow_const 2).ennreal_ofReal
  refine tendsto_lintegral_windows (endpointTilt ι f) hm (fun w => ?_) hmono hlim
  have ht : (1 : unitInterval) ∉ Ioo (0 : unitInterval) 1 := fun h => lt_irrefl _ h.2
  simp only [driftProcess, dite_eq_right ht, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    ENNReal.ofReal_zero]

end QD.FollmerDrift.Follmer
