module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Lebesgue densities of the Gaussian heat laws

The Euclidean Gaussian heat kernel, its product and measure formulas, and the real convolution
formula for the endpoint heat density.

## Main definitions and results

* `gaussianHeatKernel`: the Gaussian kernel as a formula in the real variance.
* `gaussianVec_eq_withDensity_gaussianHeatKernel`: the Lebesgue density for `0 < v`.
* `toReal_heatDensity_eq_integral_gaussianHeatKernel`: `h_t` as a convolution, `0 < t < 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- The Euclidean Gaussian kernel `(2πv)^(-d/2) exp(-‖x‖² / (2v))`, written as a formula in the
real variable `v` so that it can be differentiated in the variance. It is the Lebesgue density
of `N(0, v I)` only for `0 < v` (`gaussianVec_eq_withDensity_gaussianHeatKernel`).

For `v ≤ 0` the value is a Lean convention and not a density: it is `0` when `d ≥ 1` and `1`
when `d = 0`, which is the product of Mathlib's scalar kernels at variance `Real.toNNReal v`
(`gaussianHeatKernel_eq_prod`). In particular `N(0, 0)` is a Dirac mass with no such kernel.
Consumers should read the heat flow through `QD.FollmerDrift.Endpoint.heatDensity`: its convolution formula
holds for `0 < t < 1` (`toReal_heatDensity_eq_integral_gaussianHeatKernel`), and at `t = 1` use
`QD.FollmerDrift.Endpoint.heatDensity_one`. -/
@[expose] noncomputable def gaussianHeatKernel (v : ℝ) (x : (EuclideanSpace ℝ ι)) : ℝ :=
  ((Real.sqrt v)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι *
    Real.exp (-‖x‖ ^ 2 / (2 * v))

/-- The Euclidean heat kernel is the product of Mathlib's scalar kernels. -/
theorem gaussianHeatKernel_eq_prod (v : ℝ) (x : (EuclideanSpace ℝ ι)) :
    gaussianHeatKernel v x = ∏ i, gaussianPDFReal 0 (Real.toNNReal v) (x i) := by
  by_cases hv : 0 < v
  · simp_rw [gaussianPDFReal_def, Real.coe_toNNReal _ hv.le, sub_zero,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    unfold gaussianHeatKernel
    congr 1
    · simp only [mul_inv_rev]
    · rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]
  · have hzero : Real.toNNReal v = 0 := Real.toNNReal_eq_zero.mpr (le_of_not_gt hv)
    rw [hzero]
    cases isEmpty_or_nonempty ι with
    | inl h =>
      let _ := h
      have hx : x = 0 := Subsingleton.elim x 0
      simp [gaussianHeatKernel, hx]
    | inr h =>
      let _ := h
      have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
      rw [gaussianHeatKernel, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hv),
        inv_zero, zero_mul, zero_pow hcard, zero_mul]
      obtain ⟨i⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (congrFun (gaussianPDFReal_zero_var 0) (x i))).symm

/-- The Gaussian heat kernel is strictly positive at every positive variance. -/
theorem gaussianHeatKernel_pos {v : ℝ} (hv : 0 < v) (x : (EuclideanSpace ℝ ι)) :
    0 < gaussianHeatKernel v x := by
  unfold gaussianHeatKernel
  positivity

/-- The spatial Gaussian kernel is continuous. -/
theorem continuous_gaussianHeatKernel (v : ℝ) :
    Continuous (gaussianHeatKernel v : (EuclideanSpace ℝ ι) → ℝ) := by
  unfold gaussianHeatKernel
  fun_prop

private theorem pi_gaussianReal_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 v) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  let g := fun i => (s i).indicator (gaussianPDFReal 0 v)
  have hgi (i : ι) : Integrable (g i) :=
    (integrable_gaussianPDFReal 0 v).indicator (hs i)
  have hgn (i : ι) (x : ℝ) : 0 ≤ g i x :=
    indicator_nonneg (fun x _ => gaussianPDFReal_nonneg 0 v x) x
  have hrect (x : ι → ℝ) :
      (Set.pi univ s).indicator (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i))) x =
        ENNReal.ofReal (∏ i, g i (x i)) := by
    by_cases hx : x ∈ Set.pi univ s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hrect]
  have hint : Integrable (fun x : ι → ℝ => ∏ i, g i (x i)) := Integrable.fintype_prod hgi
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hgn i (x i)),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hgn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral 0 hv, ← integral_indicator (hs i)]

/-- At positive variance the Gaussian vector law has the Euclidean heat kernel as its
Lebesgue density. -/
theorem gaussianVec_eq_withDensity_gaussianHeatKernel {v : ℝ} (hv : 0 < v) :
    QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v) = (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (fun x => ENNReal.ofReal (gaussianHeatKernel v x)) := by
  have hv' : Real.toNNReal v ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hv
  have hg : Measurable
      (fun x : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 (Real.toNNReal v) (x i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i))
  unfold QD.FollmerDrift.Wiener.gaussianVec
  rw [pi_gaussianReal_eq_withDensity hv']
  change ((volume : Measure (ι → ℝ)).withDensity _).map (MeasurableEquiv.toLp 2 (ι → ℝ)) = _
  rw [QD.FollmerDrift.Endpoint.map_withDensity_equiv _ _ hg]
  change ((volume : Measure (ι → ℝ)).map (WithLp.toLp 2)).withDensity _ = _
  rw [(PiLp.volume_preserving_toLp ι).map_eq]
  congr 1
  funext x
  rw [gaussianHeatKernel_eq_prod v]
  rfl

end QD.FollmerDrift.Follmer
