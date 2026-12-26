module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftFreeze
import Mathlib.Probability.Independence.Integration

/-!
# Second moment of the future increment under an endpoint tilt

The centred bridge is independent of the endpoint, so the cross term in the squared
future increment has zero mean.

## Main results

* `lintegral_norm_sq_sub_eval_eq`: the exact second moment of `W₁ - W_t` under the tilt.
-/

public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Endpoint QD.FollmerDrift.Wiener QD.FollmerDrift.BridgeLift
open scoped ENNReal NNReal

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


private theorem integrable_sq_eval_coord {X : Type*} [MeasurableSpace X] {P : Measure X}
    {Z : X → (EuclideanSpace ℝ ι)} (hm : Measurable Z) (hi : Integrable (fun x => ‖Z x‖ ^ 2) P) (i : ι) :
    Integrable (fun x => (Z x i) ^ 2) P := by
  have hcoord : Measurable (fun x => Z x i) := (measurable_pi_apply i).comp
    ((PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable.comp hm)
  refine hi.mono' (hcoord.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (Z x j)) (Finset.mem_univ i)

private theorem integral_sq_smul_sub_indep {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {A B : X → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hiA : Integrable (fun x => A x ^ 2) P) (hiB : Integrable (fun x => B x ^ 2) P)
    (hind : IndepFun A B P) (hB0 : (∫ x, B x ∂P) = 0) (v : ℝ) :
    (∫ x, (v * A x - B x) ^ 2 ∂P) =
      v ^ 2 * (∫ x, A x ^ 2 ∂P) + ∫ x, B x ^ 2 ∂P := by
  have hAi := ((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hiA)).integrable one_le_two
  have hBi := ((memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hiB)).integrable one_le_two
  have hABi : Integrable (fun x => A x * B x) P := hind.integrable_mul hAi hBi
  have hAB := hind.integral_fun_mul_eq_mul_integral hA.aestronglyMeasurable hB.aestronglyMeasurable
  rw [hB0, mul_zero] at hAB
  have hAlg (x : X) :
      (v * A x - B x) ^ 2 = v ^ 2 * A x ^ 2 + B x ^ 2 - (2 * v) * (A x * B x) := by ring
  simp_rw [hAlg]
  have hSum : Integrable (fun x => v ^ 2 * A x ^ 2 + B x ^ 2) P :=
    (hiA.const_mul _).add hiB
  rw [integral_sub hSum (hABi.const_mul _)]
  rw [integral_add (hiA.const_mul _) hiB, integral_const_mul, integral_const_mul, hAB]
  simp

/-- The exact second moment of the future increment under the endpoint tilt. -/
theorem lintegral_norm_sq_sub_eval_eq {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) :
    (∫⁻ w : (WienerPath ι), ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂endpointTilt ι f) =
      ENNReal.ofReal ((1 - (t : ℝ)) ^ 2) *
        (∫⁻ w : (WienerPath ι), ENNReal.ofReal (‖w 1‖ ^ 2) ∂endpointTilt ι f) +
      ENNReal.ofReal ((Fintype.card ι : ℝ) * ((t : ℝ) * (1 - (t : ℝ)))) := by
  let P := endpointTilt ι f
  let : IsProbabilityMeasure P := hf.isProbabilityMeasure_endpointTilt
  let Z := fun w : (WienerPath ι) => w 1
  let b := fun w : (WienerPath ι) => bridgeMap w t
  let v := 1 - (t : ℝ)
  have hZm : Measurable Z := measurable_eval_one
  have hbm : Measurable b := (continuous_eval_const t).measurable.comp measurable_bridgeMap
  have hiZ : Integrable (fun w => ‖Z w‖ ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hZm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).1 (lintegral_norm_sq_endpointTilt_lt_top hf).ne
  have hbpdf := map_bridgeMap_endpointTilt (ι := ι) hf.measurable hf.lintegral_eq_one
  have hNorm : Measurable (fun w : (WienerPath ι) => ‖w t‖ ^ 2) :=
    (continuous_eval_const t).measurable.norm.pow_const 2
  have hib : Integrable (fun w => ‖b w‖ ^ 2) P := by
    have h := integrable_norm_sq_eval_bridgeLaw (ι := ι) t
    rw [← hbpdf, integrable_map_measure hNorm.aestronglyMeasurable
      measurable_bridgeMap.aemeasurable] at h
    exact h
  have hbi (i : ι) : (∫ w, b w i ∂P) = 0 := by
    have h := integral_eval_bridgeLaw ι i t
    rw [← hbpdf, integral_map measurable_bridgeMap.aemeasurable
      (measurable_eval_coord t i).aestronglyMeasurable] at h
    exact h
  have hInd := indepFun_bridgeMap_eval_one_endpointTilt (ι := ι) hf.measurable hf.lintegral_eq_one
  have hZi (i : ι) : Measurable (fun w => Z w i) := measurable_eval_coord 1 i
  have hBi (i : ι) : Measurable (fun w => b w i) :=
    (measurable_eval_coord t i).comp measurable_bridgeMap
  have hCoord (i : ι) :
      (∫ w, (v * Z w i - b w i) ^ 2 ∂P) =
        v ^ 2 * (∫ w, (Z w i) ^ 2 ∂P) + ∫ w, (b w i) ^ 2 ∂P := by
    exact integral_sq_smul_sub_indep (hZi i) (hBi i)
      (integrable_sq_eval_coord hZm hiZ i) (integrable_sq_eval_coord hbm hib i)
      (hInd.symm.comp (measurable_pi_apply i |>.comp
        (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable) (measurable_eval_coord t i))
      (hbi i) v
  have hSubM : Measurable (fun w : (WienerPath ι) => w 1 - w t) :=
    hZm.sub (continuous_eval_const t).measurable
  have hiSub : Integrable (fun w : (WienerPath ι) => ‖w 1 - w t‖ ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hSubM.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).1 (lintegral_norm_sq_sub_eval_lt_top hf t).ne
  have hExpand (w : (WienerPath ι)) (i : ι) : (w 1 - w t) i = v * Z w i - b w i := by
    rw [eval_one_sub_eval]
    rfl
  have hInt :
      (∫ w : (WienerPath ι), ‖w 1 - w t‖ ^ 2 ∂P) =
        v ^ 2 * (∫ w, ‖Z w‖ ^ 2 ∂P) + ∫ w, ‖b w‖ ^ 2 ∂P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun i _ => integrable_sq_eval_coord hSubM hiSub i),
      integral_finsetSum _ (fun i _ => integrable_sq_eval_coord hZm hiZ i),
      integral_finsetSum _ (fun i _ => integrable_sq_eval_coord hbm hib i),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp_rw [hExpand]; exact hCoord i
  have hbMoment : (∫ w, ‖b w‖ ^ 2 ∂P) =
      (Fintype.card ι : ℝ) * ((t : ℝ) * (1 - (t : ℝ))) := by
    have h := integral_norm_sq_eval_bridgeLaw (ι := ι) t
    rw [← hbpdf, integral_map measurable_bridgeMap.aemeasurable hNorm.aestronglyMeasurable] at h
    exact h
  rw [← ofReal_integral_eq_lintegral_ofReal hiSub (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hiZ (ae_of_all _ fun _ => sq_nonneg _), hInt, hbMoment,
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))),
    ENNReal.ofReal_mul (sq_nonneg _)]

end QD.FollmerDrift.Follmer
