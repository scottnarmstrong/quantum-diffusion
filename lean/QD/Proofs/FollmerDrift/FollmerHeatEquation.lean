module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatGradient
public import QD.Proofs.FollmerDrift.FollmerHeatKernel
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Heat equations for the Euclidean Gaussian and endpoint density

The variance derivative of the Gaussian kernel is half
its spatial Laplacian. The endpoint convolution has remaining variance `1 - t`.

## Main results

* `hasDerivAt_gaussianHeatKernel`: the forward equation `∂ᵥ p = Δp / 2` for `0 < v`.
* `contDiff_toReal_heatDensity`: `h_t` is `C²` in space for `0 < t < 1`.
* `hasDerivAt_toReal_heatDensity`: the backward equation `∂ₜ h = -Δh / 2`.
* `tendstoLocallyUniformly_toReal_heatDensity_and_fderiv`: interior limits from `L¹(γ)`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped ENNReal NNReal Laplacian Topology ContDiff

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- The common Gaussian factor for the Lebesgue kernel and the density ratio. -/
private noncomputable def gaussianFactor (a v : ℝ) (w z : (EuclideanSpace ℝ ι)) : ℝ :=
  (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (a - ‖z - w‖ ^ 2 / (2 * v))

private theorem hasDerivAt_gaussianFactor (a : ℝ) {v : ℝ} (hv : 0 < v) (w z : (EuclideanSpace ℝ ι)) :
    HasDerivAt (fun u => gaussianFactor a u w z)
      (gaussianFactor a v w z *
        (‖z - w‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v) / 2) v := by
  have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hn := (((Real.hasDerivAt_sqrt hv.ne').inv hs).pow (Fintype.card ι))
  have he := (((hasDerivAt_inv hv.ne').const_mul (‖z - w‖ ^ 2 / 2)).const_sub a).exp
  have harg (u : ℝ) : a - ‖z - w‖ ^ 2 / (2 * u) =
      a - ‖z - w‖ ^ 2 / 2 * u⁻¹ := by ring
  unfold gaussianFactor
  simp_rw [harg]
  convert hn.mul he using 1
  generalize hcard : Fintype.card ι = d
  have hsq := Real.sq_sqrt hv.le
  cases d with
  | zero => simp; ring
  | succ d =>
    push_cast
    simp only [Pi.inv_apply, Pi.pow_apply, pow_succ ((√v)⁻¹) d]
    field_simp
    ring_nf
    rw [hsq]
    ring

private theorem hasFDerivAt_gaussianFactor (a v : ℝ) (w z : (EuclideanSpace ℝ ι)) :
    HasFDerivAt (fun y => gaussianFactor a v y z)
      ((gaussianFactor a v w z / v) • innerSL ℝ (z - w)) w := by
  have h := (hasStrictFDerivAt_norm_sq (z - w)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_sub z)
  have h' := ((((h.const_mul (2 * v)⁻¹).const_sub a).exp).const_mul
    ((Real.sqrt v)⁻¹ ^ Fintype.card ι))
  have he (y : (EuclideanSpace ℝ ι)) : a - ‖z - y‖ ^ 2 / (2 * v) =
      a - (2 * v)⁻¹ * ‖z - y‖ ^ 2 := by rw [div_eq_inv_mul]
  unfold gaussianFactor
  simp_rw [he]
  convert h' using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_neg_right, div_eq_inv_mul, Function.comp_apply]
  ring

private noncomputable def realInnerCLM : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := innerSL ℝ
      map_add' := fun x y => by
        ext u
        exact inner_add_left x y u
      map_smul' := fun r x => by
        ext u
        exact real_inner_smul_left x u r }
    1 (by intro x; rw [one_mul]; exact (innerSL_apply_norm ℝ x).le)

private theorem realInnerCLM_apply (x u : (EuclideanSpace ℝ ι)) : realInnerCLM x u = inner ℝ x u := rfl

private theorem hasFDerivAt_gaussianFactor_fderiv (a v : ℝ) (w z : (EuclideanSpace ℝ ι)) :
    HasFDerivAt (fderiv ℝ (fun y => gaussianFactor a v y z))
      (((gaussianFactor a v w z / v ^ 2) •
        ((innerSL ℝ (z - w)).smulRight (innerSL ℝ (z - w)))) -
        (gaussianFactor a v w z / v) • (realInnerCLM : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ)) w := by
  have h' : fderiv ℝ (fun y => gaussianFactor a v y z) =
      fun y => (gaussianFactor a v y z / v) • innerSL ℝ (z - y) :=
    funext fun y => (hasFDerivAt_gaussianFactor a v y z).fderiv
  rw [h']
  have hu := (realInnerCLM : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ).hasFDerivAt.comp w
    ((hasFDerivAt_id w).const_sub z)
  have hd := ((hasFDerivAt_gaussianFactor a v w z).const_mul v⁻¹).smul hu
  simp_rw [← div_eq_inv_mul] at hd
  convert hd using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    realInnerCLM_apply, innerSL_apply_apply, map_neg, smul_eq_mul,
    div_eq_mul_inv, Function.comp_apply, id_eq]
  ring

private theorem laplacian_eq_sum_fderiv (g : (EuclideanSpace ℝ ι) → ℝ) (w : (EuclideanSpace ℝ ι)) :
    (Laplacian.laplacian g) w = ∑ i, fderiv ℝ (fderiv ℝ g) w (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun ι ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem laplacian_gaussianFactor (a v : ℝ) (w z : (EuclideanSpace ℝ ι)) :
    (Laplacian.laplacian fun y => gaussianFactor a v y z) w =
      gaussianFactor a v w z * (‖z - w‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v) := by
  rw [laplacian_eq_sum_fderiv, (hasFDerivAt_gaussianFactor_fderiv a v w z).fderiv]
  have hb (i : ι) : inner ℝ (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun ι ℝ).norm_eq_one, one_pow]
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply,
    realInnerCLM_apply, EuclideanSpace.inner_basisFun_real, hb, mul_one]
  calc
    _ = ∑ i, (gaussianFactor a v w z / v ^ 2 * (z - w) i ^ 2 -
        gaussianFactor a v w z / v) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

private theorem gaussianHeatKernel_eq_factor (v : ℝ) (x : (EuclideanSpace ℝ ι)) :
    gaussianHeatKernel v x =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * gaussianFactor 0 v x 0 := by
  simp only [gaussianHeatKernel, gaussianFactor, zero_sub, norm_neg, mul_pow, neg_div]
  ring

/-- The variance derivative of the Gaussian heat kernel in radial coordinates. -/
theorem hasDerivAt_gaussianHeatKernel_variance (v : ℝ) (hv : 0 < v) (x : (EuclideanSpace ℝ ι)) :
    HasDerivAt (gaussianHeatKernel · x)
      (gaussianHeatKernel v x * (‖x‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v) / 2) v := by
  simp_rw [gaussianHeatKernel_eq_factor]
  convert (hasDerivAt_gaussianFactor 0 hv x (0 : (EuclideanSpace ℝ ι))).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι) using 1
  simp only [zero_sub, norm_neg]
  ring

/-- Spatial Fréchet derivative of the Gaussian heat kernel. The identity holds for every real
`v`. For `v ≤ 0` it concerns the convention of `gaussianHeatKernel`, not a Gaussian density. -/
theorem hasFDerivAt_gaussianHeatKernel (v : ℝ) (x : (EuclideanSpace ℝ ι)) :
    HasFDerivAt (gaussianHeatKernel v)
      (-(gaussianHeatKernel v x / v) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_gaussianFactor 0 v x (0 : (EuclideanSpace ℝ ι))).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)
  have heq : (gaussianHeatKernel v : (EuclideanSpace ℝ ι) → ℝ) = _ := funext (gaussianHeatKernel_eq_factor v)
  rw [heq]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro y
  simp only [smul_apply, smul_eq_mul, zero_sub, innerSL_apply_apply, inner_neg_left,
    div_eq_mul_inv]
  ring

private noncomputable def endpointRatio (v : ℝ) (w z : (EuclideanSpace ℝ ι)) : ℝ :=
  gaussianFactor (‖z‖ ^ 2 / 2) v w z

private noncomputable def endpointRatioDeriv (v : ℝ) (w z : (EuclideanSpace ℝ ι)) : (EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  (endpointRatio v w z / v) • innerSL ℝ (z - w)

private noncomputable def endpointRatioHessian (v : ℝ) (w z : (EuclideanSpace ℝ ι)) : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  (endpointRatio v w z / v ^ 2) • ((innerSL ℝ (z - w)).smulRight (innerSL ℝ (z - w))) -
    (endpointRatio v w z / v) • realInnerCLM

private noncomputable def endpointRatioTime (v : ℝ) (w z : (EuclideanSpace ℝ ι)) : ℝ :=
  endpointRatio v w z * ((Fintype.card ι : ℝ) / v - ‖z - w‖ ^ 2 / v ^ 2) / 2

private theorem endpointRatio_nonneg (v : ℝ) (w z : (EuclideanSpace ℝ ι)) : 0 ≤ endpointRatio v w z := by
  unfold endpointRatio gaussianFactor
  positivity

private theorem continuous_endpointRatio_w (v : ℝ) (z : (EuclideanSpace ℝ ι)) :
    Continuous (fun w => endpointRatio v w z) := by
  exact continuous_iff_continuousAt.mpr fun w =>
    (hasFDerivAt_gaussianFactor (‖z‖ ^ 2 / 2) v w z).continuousAt

private theorem continuous_endpointRatio_z (v : ℝ) (w : (EuclideanSpace ℝ ι)) :
    Continuous (endpointRatio v w) := by
  unfold endpointRatio gaussianFactor
  fun_prop

private theorem bound_endpointRatio {a b R : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (w z : (EuclideanSpace ℝ ι)), t ∈ Icc a b → ‖w‖ ≤ R →
      endpointRatio (1 - t) w z * (1 + ‖z - w‖ ^ 2) ≤ C := by
  let A := fun p : ℝ × (EuclideanSpace ℝ ι) => (Real.sqrt (1 - p.1))⁻¹ ^ Fintype.card ι *
    Real.exp (‖p.2‖ ^ 2 / (2 * p.1))
  let Q := fun p : ℝ × (EuclideanSpace ℝ ι) => 2 * (2 * (1 - p.1) / p.1) +
    2 * (p.1⁻¹ - 1) ^ 2 * ‖p.2‖ ^ 2
  let S := Icc a b ×ˢ Metric.closedBall (0 : (EuclideanSpace ℝ ι)) R
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun p => A p * (1 + Q p)) S := by
    intro p hp
    have ht : 0 < p.1 := ha.trans_le hp.1.1
    have hv : 0 < 1 - p.1 := sub_pos.mpr (hp.1.2.trans_lt hb)
    have h1 : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => (Real.sqrt (1 - q.1))⁻¹) p :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).continuousAt).inv₀
        (Real.sqrt_pos.2 hv).ne'
    have h2 : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => (q.1)⁻¹) p :=
      continuous_fst.continuousAt.inv₀ ht.ne'
    have h3 : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => 2 * q.1) p :=
      (continuous_const.mul continuous_fst).continuousAt
    have h4 : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => (2 * (1 - q.1)) / q.1) p :=
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousAt.div
        continuous_fst.continuousAt ht.ne'
    have hnorm : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => ‖q.2‖ ^ 2) p := by fun_prop
    have he : ContinuousAt (fun q : ℝ × (EuclideanSpace ℝ ι) => Real.exp (‖q.2‖ ^ 2 / (2 * q.1))) p :=
      Real.continuous_exp.continuousAt.comp
        (hnorm.div h3 (mul_ne_zero (by norm_num) ht.ne'))
    have hA : ContinuousAt A p := (h1.pow (Fintype.card ι)).mul he
    have hQ : ContinuousAt Q p :=
      (continuousAt_const.mul h4).add
        ((continuousAt_const.mul ((h2.sub continuousAt_const).pow 2)).mul hnorm)
    exact (hA.mul (continuousAt_const.add hQ)).continuousWithinAt
  obtain ⟨C, hC⟩ := hS.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, fun t w z ht hw => ?_⟩
  have ht' : 0 < t := ha.trans_le ht.1
  have hv : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hb)
  have hvt : (1 - t) + t = 1 := by ring
  have h0 : endpointRatio (1 - t) w z ≤ A (t, w) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (QD.FollmerDrift.Endpoint.gaussianRatio_exponent_le hv ht' hvt z w))
      (by positivity)
  have h2 : endpointRatio (1 - t) w z * ‖z - w‖ ^ 2 ≤ A (t, w) * Q (t, w) :=
    QD.FollmerDrift.Endpoint.gaussianRatio_mul_norm_sq_le hv ht' hvt z w
  have hp : (t, w) ∈ S := ⟨ht, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  calc
    _ = endpointRatio (1 - t) w z + endpointRatio (1 - t) w z * ‖z - w‖ ^ 2 := by ring
    _ ≤ A (t, w) + A (t, w) * Q (t, w) := add_le_add h0 h2
    _ = A (t, w) * (1 + Q (t, w)) := by ring
    _ ≤ C := hC (mem_image_of_mem _ hp)
    _ ≤ max C 0 := le_max_left _ _

private theorem norm_realInnerCLM_le : ‖(realInnerCLM : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro x
    rw [one_mul]
    exact (innerSL_apply_norm ℝ x).le)

private theorem norm_endpointRatioHessian_le {v : ℝ} (hv : 0 < v) (w z : (EuclideanSpace ℝ ι)) :
    ‖endpointRatioHessian v w z‖ ≤
      endpointRatio v w z * (v⁻¹ ^ 2 * ‖z - w‖ ^ 2 + v⁻¹) := by
  have hK := endpointRatio_nonneg v w z
  unfold endpointRatioHessian
  refine (norm_sub_le
    ((endpointRatio v w z / v ^ 2) • (innerSL ℝ (z - w)).smulRight (innerSL ℝ (z - w)))
    ((endpointRatio v w z / v) • (realInnerCLM : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ))).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _)
    (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
    Real.norm_of_nonneg (div_nonneg hK (sq_nonneg v)),
    Real.norm_of_nonneg (div_nonneg hK hv.le)]
  calc
    _ ≤ endpointRatio v w z / v ^ 2 * (‖z - w‖ * ‖z - w‖) +
        endpointRatio v w z / v * 1 := by
      gcongr
      exact norm_realInnerCLM_le
    _ = _ := by ring

private theorem norm_endpointRatioDeriv_le {v : ℝ} (hv : 0 < v) (w z : (EuclideanSpace ℝ ι)) :
    ‖endpointRatioDeriv v w z‖ ≤
      v⁻¹ * (endpointRatio v w z * (1 + ‖z - w‖ ^ 2)) := by
  have hK := endpointRatio_nonneg v w z
  rw [endpointRatioDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (div_nonneg hK hv.le)]
  calc
    _ = v⁻¹ * (endpointRatio v w z * ‖z - w‖) := by ring
    _ ≤ _ := by
      gcongr
      nlinarith only [sq_nonneg (‖z - w‖ - 1 / 2)]

private theorem norm_endpointRatioTime_le {v : ℝ} (hv : 0 < v) (w z : (EuclideanSpace ℝ ι)) :
    ‖endpointRatioTime v w z‖ ≤
      ((Fintype.card ι : ℝ) * v⁻¹ + v⁻¹ ^ 2) *
        (endpointRatio v w z * (1 + ‖z - w‖ ^ 2)) := by
  let d : ℝ := Fintype.card ι
  let r := ‖z - w‖ ^ 2
  have hK := endpointRatio_nonneg v w z
  have hd : 0 ≤ d := by positivity
  have hr : 0 ≤ r := by positivity
  have hi : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
  change ‖endpointRatio v w z * (d / v - r / v ^ 2) / 2‖ ≤ _
  rw [norm_div, norm_mul, Real.norm_of_nonneg hK, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm : ‖d / v - r / v ^ 2‖ ≤ d / v + r / v ^ 2 := by
    calc _ ≤ ‖d / v‖ + ‖r / v ^ 2‖ := norm_sub_le _ _
         _ = _ := by
           rw [Real.norm_of_nonneg (div_nonneg hd hv.le),
             Real.norm_of_nonneg (div_nonneg hr (sq_nonneg v))]
  calc
    _ ≤ endpointRatio v w z * (d / v + r / v ^ 2) := by
      calc _ ≤ endpointRatio v w z * ‖d / v - r / v ^ 2‖ := by
             exact div_le_self (mul_nonneg hK (norm_nonneg _)) (by norm_num)
           _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hK
    _ = endpointRatio v w z * (d * v⁻¹ + r * v⁻¹ ^ 2) := by ring
    _ ≤ _ := by
      change _ ≤ (d * v⁻¹ + v⁻¹ ^ 2) * (endpointRatio v w z * (1 + r))
      have hcross : 0 ≤ d * v⁻¹ * r + v⁻¹ ^ 2 := by positivity
      nlinarith only [mul_nonneg hK hcross]

private theorem bound_endpointRatioDerivatives {v : ℝ} (hv : 0 < v)
    {L : ℝ} (hL : v⁻¹ ≤ L) (w z : (EuclideanSpace ℝ ι)) :
    let C := L + L ^ 2 + (Fintype.card ι : ℝ) * L
    let W := endpointRatio v w z * (1 + ‖z - w‖ ^ 2)
    ‖endpointRatioDeriv v w z‖ ≤ C * W ∧ ‖endpointRatioHessian v w z‖ ≤ C * W ∧
      ‖endpointRatioTime v w z‖ ≤ C * W := by
  dsimp only
  have hL0 := (inv_nonneg.mpr hv.le).trans hL
  have hL2 := pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hL 2
  have hK := endpointRatio_nonneg v w z
  have hW : 0 ≤ endpointRatio v w z * (1 + ‖z - w‖ ^ 2) := by positivity
  have hd : 0 ≤ (Fintype.card ι : ℝ) * L := by positivity
  refine ⟨(norm_endpointRatioDeriv_le hv w z).trans ?_,
    (norm_endpointRatioHessian_le hv w z).trans ?_,
    (norm_endpointRatioTime_le hv w z).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hL, hd, sq_nonneg L]) hW
  · have hsum : v⁻¹ ^ 2 * ‖z - w‖ ^ 2 + v⁻¹ ≤
        L ^ 2 * ‖z - w‖ ^ 2 + L :=
      add_le_add (mul_le_mul_of_nonneg_right hL2 (sq_nonneg _)) hL
    refine (mul_le_mul_of_nonneg_left hsum hK).trans ?_
    have hextra : 0 ≤ endpointRatio v w z *
        ((Fintype.card ι : ℝ) * L * (1 + ‖z - w‖ ^ 2) + L ^ 2 + L * ‖z - w‖ ^ 2) :=
      mul_nonneg hK (by positivity)
    nlinarith only [hextra]
  · have hdL := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    exact mul_le_mul_of_nonneg_right (by linarith only [hL2, hdL, hL0]) hW

private theorem eventually_bound_endpointRatio {p₀ : ℝ × (EuclideanSpace ℝ ι)}
    (h0 : 0 < p₀.1) (h1 : p₀.1 < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ∀ z : (EuclideanSpace ℝ ι),
      ‖endpointRatio (1 - p.1) p.2 z‖ ≤ C ∧
      ‖endpointRatioDeriv (1 - p.1) p.2 z‖ ≤ C ∧
      ‖endpointRatioHessian (1 - p.1) p.2 z‖ ≤ C ∧
      ‖endpointRatioTime (1 - p.1) p.2 z‖ ≤ C := by
  let a := p₀.1 / 2
  let b := (1 + p₀.1) / 2
  let R := ‖p₀.2‖ + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  obtain ⟨M, hM, hbound⟩ := bound_endpointRatio (ι := ι) (R := R) ha hb
  let L := (1 - b)⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let d : ℝ := Fintype.card ι
  have hd : 0 ≤ d := by positivity
  refine ⟨(1 + L + L ^ 2 + d * L) * M, by positivity, ?_⟩
  have e1 : ∀ᶠ p in 𝓝 p₀, a < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (by dsimp [a]; linarith))
  have e2 : ∀ᶠ p in 𝓝 p₀, p.1 < b :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by dsimp [b]; linarith))
  have e3 : ∀ᶠ p in 𝓝 p₀, ‖p.2‖ < R :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (by dsimp [R]; linarith))
  filter_upwards [e1, e2, e3] with p hp1 hp2 hp3 z
  let v := 1 - p.1
  have hv : 0 < v := sub_pos.mpr (hp2.trans hb)
  have hi : v⁻¹ ≤ L := inv_anti₀ (sub_pos.mpr hb) (by dsimp [v]; linarith)
  have hK := endpointRatio_nonneg v p.2 z
  have hB := hbound p.1 p.2 z ⟨hp1.le, hp2.le⟩ hp3.le
  let D := L + L ^ 2 + d * L
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hderiv := bound_endpointRatioDerivatives hv hi p.2 z
  have hweighted :
      D * (endpointRatio v p.2 z * (1 + ‖z - p.2‖ ^ 2)) ≤ (1 + L + L ^ 2 + d * L) * M :=
    (mul_le_mul_of_nonneg_left hB hD).trans (by dsimp [D]; linarith only [hM])
  refine ⟨?_, hderiv.1.trans hweighted, hderiv.2.1.trans hweighted, hderiv.2.2.trans hweighted⟩
  rw [Real.norm_of_nonneg hK]
  calc
    _ ≤ endpointRatio v p.2 z * (1 + ‖z - p.2‖ ^ 2) := by
      nlinarith only [mul_nonneg hK (sq_nonneg ‖z - p.2‖)]
    _ ≤ M := hB
    _ ≤ _ := by nlinarith only [mul_nonneg hD hM, show D = _ from rfl]

private theorem continuous_endpointRatioDeriv_z (v : ℝ) (w : (EuclideanSpace ℝ ι)) :
    Continuous (endpointRatioDeriv v w) := by
  unfold endpointRatioDeriv
  exact ((continuous_endpointRatio_z v w).div_const v).smul
    ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))

private theorem continuous_endpointRatioHessian_w (v : ℝ) (z : (EuclideanSpace ℝ ι)) :
    Continuous (fun w => endpointRatioHessian v w z) := by
  have hc : Continuous (fun w : (EuclideanSpace ℝ ι) => innerSL ℝ (z - w)) :=
    (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)
  unfold endpointRatioHessian
  have hK := continuous_endpointRatio_w v z
  have hProd : Continuous (fun w : (EuclideanSpace ℝ ι) => (innerSL ℝ (z - w)).smulRight (innerSL ℝ (z - w))) :=
    (isBoundedBilinearMap_smulRight :
      IsBoundedBilinearMap ℝ (fun p : ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) × ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) =>
        p.1.smulRight p.2)).continuous.comp (hc.prodMk hc)
  exact ((hK.div_const _).smul hProd).sub ((hK.div_const _).smul continuous_const)

private theorem continuous_endpointRatioHessian_z (v : ℝ) (w : (EuclideanSpace ℝ ι)) :
    Continuous (endpointRatioHessian v w) := by
  have hc : Continuous (fun z : (EuclideanSpace ℝ ι) => innerSL ℝ (z - w)) :=
    (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
  unfold endpointRatioHessian
  have hK := continuous_endpointRatio_z v w
  have hProd : Continuous (fun z : (EuclideanSpace ℝ ι) => (innerSL ℝ (z - w)).smulRight (innerSL ℝ (z - w))) :=
    (isBoundedBilinearMap_smulRight :
      IsBoundedBilinearMap ℝ (fun p : ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) × ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) =>
        p.1.smulRight p.2)).continuous.comp (hc.prodMk hc)
  exact ((hK.div_const _).smul hProd).sub ((hK.div_const _).smul continuous_const)

private theorem integrable_of_continuous_of_bound {G : Type*} [NormedAddCommGroup G]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] {K : (EuclideanSpace ℝ ι) → G} (hK : Continuous K) {C : ℝ}
    (hC : ∀ z, ‖K z‖ ≤ C) : Integrable K μ :=
  (integrable_const C).mono' hK.aestronglyMeasurable (ae_of_all _ hC)

private theorem heatDensity_toReal_eq_integral_ratio {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {t : unitInterval} (h1 : (t : ℝ) < 1) (w : (EuclideanSpace ℝ ι)) :
    (QD.FollmerDrift.Endpoint.heatDensity f t w).toReal =
      ∫ z, endpointRatio (1 - (t : ℝ)) w z ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity f := by
  rw [QD.FollmerDrift.Endpoint.heatDensity_eq_lintegral_density hf h1 w]
  change (∫⁻ z, ENNReal.ofReal (endpointRatio (1 - (t : ℝ)) w z) * f z
    ∂stdGaussian (EuclideanSpace ℝ ι)).toReal = _
  have hm : Measurable (fun z => ENNReal.ofReal (endpointRatio (1 - (t : ℝ)) w z)) :=
    ENNReal.measurable_ofReal.comp (continuous_endpointRatio_z _ _).measurable
  have heq := lintegral_withDensity_eq_lintegral_mul (stdGaussian (EuclideanSpace ℝ ι)) hf hm
  simp only [Pi.mul_apply] at heq
  rw [lintegral_congr (fun _ => mul_comm _ _), ← heq,
    ← integral_toReal hm.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => ENNReal.toReal_ofReal (endpointRatio_nonneg _ _ z))

private theorem hasFDerivAt_integral_endpointRatio {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    HasFDerivAt (fun w => ∫ z, endpointRatio (1 - t) w z ∂μ)
      (∫ z, endpointRatioDeriv (1 - t) w z ∂μ) w := by
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio (p₀ := (t, w)) ht.1 ht.2
  have hC' := (continuous_const.prodMk continuous_id : Continuous (fun y : (EuclideanSpace ℝ ι) => (t, y)))
    |>.continuousAt.eventually hC
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hC' ?_ ?_ ?_ ?_
    (integrable_const C) ?_
  · exact .of_forall fun y => (continuous_endpointRatio_z _ y).aestronglyMeasurable
  · exact integrable_of_continuous_of_bound (continuous_endpointRatio_z _ w)
      (fun z => (hC.self_of_nhds z).1)
  · exact (continuous_endpointRatioDeriv_z _ w).aestronglyMeasurable
  · exact ae_of_all _ fun z _ hy => (hy z).2.1
  · exact ae_of_all _ fun z y _ => hasFDerivAt_gaussianFactor (‖z‖ ^ 2 / 2) (1 - t) y z

private theorem hasFDerivAt_integral_endpointRatioDeriv {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    HasFDerivAt (fun w => ∫ z, endpointRatioDeriv (1 - t) w z ∂μ)
      (∫ z, endpointRatioHessian (1 - t) w z ∂μ) w := by
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio (p₀ := (t, w)) ht.1 ht.2
  have hC' := (continuous_const.prodMk continuous_id : Continuous (fun y : (EuclideanSpace ℝ ι) => (t, y)))
    |>.continuousAt.eventually hC
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hC' ?_ ?_ ?_ ?_
    (integrable_const C) ?_
  · exact .of_forall fun y => (continuous_endpointRatioDeriv_z _ y).aestronglyMeasurable
  · exact integrable_of_continuous_of_bound (continuous_endpointRatioDeriv_z _ w)
      (fun z => (hC.self_of_nhds z).2.1)
  · exact (continuous_endpointRatioHessian_z _ w).aestronglyMeasurable
  · exact ae_of_all _ fun z _ hy => (hy z).2.2.1
  · refine ae_of_all _ fun z y _ => ?_
    have hEq : (fun x => endpointRatioDeriv (1 - t) x z) =
        fderiv ℝ (fun x => gaussianFactor (‖z‖ ^ 2 / 2) (1 - t) x z) :=
      funext fun x => (hasFDerivAt_gaussianFactor (‖z‖ ^ 2 / 2) (1 - t) x z).fderiv.symm
    rw [hEq]
    exact hasFDerivAt_gaussianFactor_fderiv (‖z‖ ^ 2 / 2) (1 - t) y z

private theorem continuous_integral_endpointRatioHessian {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Continuous (fun w => ∫ z, endpointRatioHessian (1 - t) w z ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio (p₀ := (t, w)) ht.1 ht.2
  have hC' := (continuous_const.prodMk continuous_id : Continuous (fun y : (EuclideanSpace ℝ ι) => (t, y)))
    |>.continuousAt.eventually hC
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact .of_forall fun y => (continuous_endpointRatioHessian_z _ y).aestronglyMeasurable
  · exact hC'.mono fun _ hy => ae_of_all _ fun z => (hy z).2.2.1
  · exact ae_of_all _ fun z => (continuous_endpointRatioHessian_w _ z).continuousAt

private theorem continuous_endpointRatioTime_z (v : ℝ) (w : (EuclideanSpace ℝ ι)) :
    Continuous (endpointRatioTime v w) := by
  unfold endpointRatioTime
  have h : Continuous (fun z : (EuclideanSpace ℝ ι) => ‖z - w‖ ^ 2) := by fun_prop
  exact ((continuous_endpointRatio_z v w).mul
    (continuous_const.sub (h.div_const _))).div_const _

private theorem hasDerivAt_endpointRatio_sub {t : ℝ} (ht : t < 1) (w z : (EuclideanSpace ℝ ι)) :
    HasDerivAt (fun u => endpointRatio (1 - u) w z) (endpointRatioTime (1 - t) w z) t := by
  have h := (hasDerivAt_gaussianFactor (‖z‖ ^ 2 / 2) (sub_pos.mpr ht) w z).comp t
    ((hasDerivAt_id t).const_sub 1)
  convert h using 1
  · rfl
  · simp only [endpointRatioTime, endpointRatio]
    ring

private theorem hasDerivAt_integral_endpointRatio {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    HasDerivAt (fun u => ∫ z, endpointRatio (1 - u) w z ∂μ)
      (∫ z, endpointRatioTime (1 - t) w z ∂μ) t := by
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio (p₀ := (t, w)) ht.1 ht.2
  have hC' := (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u, w)))
    |>.continuousAt.eventually hC
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u z => endpointRatio (1 - u) w z)
    (F' := fun u z => endpointRatioTime (1 - u) w z)
    (hC'.and (gt_mem_nhds ht.2)) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · exact .of_forall fun u => (continuous_endpointRatio_z (1 - u) w).aestronglyMeasurable
  · exact integrable_of_continuous_of_bound (continuous_endpointRatio_z _ w)
      (fun z => (hC.self_of_nhds z).1)
  · exact (continuous_endpointRatioTime_z _ w).aestronglyMeasurable
  · exact ae_of_all _ fun z _ hu => (hu.1 z).2.2.2
  · exact ae_of_all _ fun z _ hu => hasDerivAt_endpointRatio_sub hu.2 w z

/-- At each interior time, the endpoint heat density of a Borel input of finite Gaussian mass
is twice continuously differentiable in space. -/
theorem contDiff_toReal_heatDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo 0 1) :
    ContDiff ℝ 2 (fun w => (QD.FollmerDrift.Endpoint.heatDensity f t w).toReal) := by
  let μ := (stdGaussian (EuclideanSpace ℝ ι)).withDensity f
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfin
  simp_rw [heatDensity_toReal_eq_integral_ratio hf ht.2]
  have hfd : fderiv ℝ (fun y => ∫ z, endpointRatio (1 - (t : ℝ)) y z ∂μ) =
      fun y => ∫ z, endpointRatioDeriv (1 - (t : ℝ)) y z ∂μ :=
    funext fun y => (hasFDerivAt_integral_endpointRatio ht y).fderiv
  have hfd' : fderiv ℝ (fun y => ∫ z, endpointRatioDeriv (1 - (t : ℝ)) y z ∂μ) =
      fun y => ∫ z, endpointRatioHessian (1 - (t : ℝ)) y z ∂μ :=
    funext fun y => (hasFDerivAt_integral_endpointRatioDeriv ht y).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv,
    hfd, contDiff_one_iff_fderiv, hfd']
  exact ⟨fun y => (hasFDerivAt_integral_endpointRatio (μ := μ) ht y).differentiableAt,
    fun h => by norm_num at h,
    fun y => (hasFDerivAt_integral_endpointRatioDeriv (μ := μ) ht y).differentiableAt,
    continuous_integral_endpointRatioHessian ht⟩

private noncomputable local instance : NormedAddCommGroup ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedAddCommGroup ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem sum_integral_apply_hessian {μ : Measure (EuclideanSpace ℝ ι)}
    {H : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ} (hi : Integrable H μ) (b : ι → (EuclideanSpace ℝ ι)) :
    (∑ i, (∫ z, H z ∂μ) (b i) (b i)) = ∫ z, ∑ i, H z (b i) (b i) ∂μ := by
  have hEval (i : ι) : Integrable (fun z => H z (b i)) μ := by
    let A : ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) →L[ℝ] ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) :=
      ContinuousLinearMap.apply ℝ ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) (b i)
    exact A.integrable_comp (𝕜 := ℝ) (𝕜' := ℝ) hi
  have hEval' (i : ι) : Integrable (fun z => H z (b i) (b i)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp (hEval i)
  rw [integral_finsetSum _ fun i _ => hEval' i]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.integral_apply hi (b i),
      ContinuousLinearMap.integral_apply (hEval i) (b i)]

private theorem sum_endpointRatioHessian (v : ℝ) (w z : (EuclideanSpace ℝ ι)) :
    (∑ i, endpointRatioHessian v w z (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i)) = -2 * endpointRatioTime v w z := by
  have hL := laplacian_gaussianFactor (‖z‖ ^ 2 / 2) v w z
  rw [laplacian_eq_sum_fderiv,
    (hasFDerivAt_gaussianFactor_fderiv (‖z‖ ^ 2 / 2) v w z).fderiv] at hL
  calc
    _ = endpointRatio v w z * (‖z - w‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v) := hL
    _ = _ := by unfold endpointRatioTime; ring

private theorem laplacian_integral_endpointRatio {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    (Laplacian.laplacian (fun y => ∫ z, endpointRatio (1 - t) y z ∂μ)) w =
      ∫ z, -2 * endpointRatioTime (1 - t) w z ∂μ := by
  have hEq : fderiv ℝ (fun y => ∫ z, endpointRatio (1 - t) y z ∂μ) =
      fun y => ∫ z, endpointRatioDeriv (1 - t) y z ∂μ :=
    funext fun y => (hasFDerivAt_integral_endpointRatio ht y).fderiv
  rw [laplacian_eq_sum_fderiv, hEq, (hasFDerivAt_integral_endpointRatioDeriv ht w).fderiv]
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio (p₀ := (t, w)) ht.1 ht.2
  have hi : Integrable (endpointRatioHessian (1 - t) w) μ :=
    integrable_of_continuous_of_bound (C := C) (continuous_endpointRatioHessian_z (1 - t) w)
      (fun z => (hC.self_of_nhds z).2.2.1)
  rw [sum_integral_apply_hessian hi (EuclideanSpace.basisFun ι ℝ)]
  exact integral_congr_ae (ae_of_all _ (sum_endpointRatioHessian (1 - t) w))

/-- The real endpoint heat density solves the backward heat equation at every interior time.
Time is extended to the real line by projection onto the unit interval, which is the identity
near the point of differentiation. -/
theorem hasDerivAt_toReal_heatDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    HasDerivAt (fun u => (QD.FollmerDrift.Endpoint.heatDensity f (projIcc 0 1 zero_le_one u) w).toReal)
      (-((Laplacian.laplacian (fun y => (QD.FollmerDrift.Endpoint.heatDensity f t y).toReal)) w) / 2) (t : ℝ) := by
  let μ := (stdGaussian (EuclideanSpace ℝ ι)).withDensity f
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfin
  simp_rw [heatDensity_toReal_eq_integral_ratio hf ht.2]
  rw [laplacian_integral_endpointRatio ht, integral_const_mul]
  have hval (x : ℝ) : -(-2 * x) / 2 = x := by ring
  rw [hval]
  refine (hasDerivAt_integral_endpointRatio (μ := μ) ht w).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu),
    heatDensity_toReal_eq_integral_ratio hf hu.2]

/-- The real endpoint heat density is jointly continuous in time and space at every interior
time for a Borel input of finite Gaussian mass. -/
theorem continuousAt_toReal_heatDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤) {p : unitInterval × (EuclideanSpace ℝ ι)}
    (ht : (p.1 : ℝ) ∈ Ioo 0 1) :
    ContinuousAt (fun q : unitInterval × (EuclideanSpace ℝ ι) => (QD.FollmerDrift.Endpoint.heatDensity f q.1 q.2).toReal) p := by
  let μ := (stdGaussian (EuclideanSpace ℝ ι)).withDensity f
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity hfin
  have htime : Continuous (fun q : unitInterval × (EuclideanSpace ℝ ι) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hvar : Continuous (fun q : unitInterval × (EuclideanSpace ℝ ι) => 1 - (q.1 : ℝ)) :=
    continuous_const.sub htime
  have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.2 ht.2
  have hparam : Continuous (fun q : unitInterval × (EuclideanSpace ℝ ι) => ((q.1 : ℝ), q.2)) :=
    htime.prodMk continuous_snd
  obtain ⟨C, _, hC⟩ := eventually_bound_endpointRatio
    (p₀ := ((p.1 : ℝ), p.2)) ht.1 ht.2
  have hdom := hparam.continuousAt.eventually hC
  have hcont : ContinuousAt (fun q : unitInterval × (EuclideanSpace ℝ ι) =>
      ∫ z, endpointRatio (1 - (q.1 : ℝ)) q.2 z ∂μ) p := by
    refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · exact .of_forall fun q => (continuous_endpointRatio_z _ q.2).aestronglyMeasurable
    · exact hdom.mono fun _ hq => ae_of_all _ fun z => (hq z).1
    · refine ae_of_all _ fun z => ?_
      have hsqrt := (Real.continuous_sqrt.comp hvar).continuousAt.inv₀
        (Real.sqrt_pos.2 hpos).ne'
      have hsq : Continuous (fun q : unitInterval × (EuclideanSpace ℝ ι) => ‖z - q.2‖ ^ 2) := by fun_prop
      have hden : Continuous (fun q : unitInterval × (EuclideanSpace ℝ ι) => 2 * (1 - (q.1 : ℝ))) :=
        continuous_const.mul hvar
      have hdiv := hsq.continuousAt.div hden.continuousAt
        (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hpos.ne')
      have harg : ContinuousAt (fun q : unitInterval × (EuclideanSpace ℝ ι) =>
          ‖z‖ ^ 2 / 2 - ‖z - q.2‖ ^ 2 / (2 * (1 - (q.1 : ℝ)))) p :=
        continuousAt_const.sub hdiv
      have he : ContinuousAt (fun q : unitInterval × (EuclideanSpace ℝ ι) =>
          Real.exp (‖z‖ ^ 2 / 2 - ‖z - q.2‖ ^ 2 / (2 * (1 - (q.1 : ℝ))))) p :=
        Real.continuous_exp.continuousAt.comp harg
      exact (hsqrt.pow (Fintype.card ι)).mul he
  refine hcont.congr ?_
  filter_upwards [htime.continuousAt.eventually (gt_mem_nhds ht.2)] with q hq
  exact (heatDensity_toReal_eq_integral_ratio hf hq q.2).symm

private theorem lintegral_lt_top_of_bound {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top ?_
  simpa only [lintegral_const, measure_univ, mul_one] using
    (lintegral_mono (μ := stdGaussian (EuclideanSpace ℝ ι)) hB)

private theorem endpointRatio_integrable_weight {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo 0 1) (w : (EuclideanSpace ℝ ι)) :
    Integrable (fun z => endpointRatio (1 - t) w z * (1 + ‖z - w‖ ^ 2)) μ := by
  obtain ⟨M, _, hM⟩ := bound_endpointRatio (ι := ι) (R := ‖w‖) ht.1 ht.2
  have hcont : Continuous (fun z : (EuclideanSpace ℝ ι) => 1 + ‖z - w‖ ^ 2) := by fun_prop
  refine integrable_of_continuous_of_bound ((continuous_endpointRatio_z _ w).mul hcont)
    (C := M) fun z => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (endpointRatio_nonneg _ _ _) (by positivity))]
  exact hM t w z ⟨le_rfl, le_rfl⟩ le_rfl

private theorem integral_endpointRatio_weight_le {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {v : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (w : (EuclideanSpace ℝ ι)) :
    (∫ z, endpointRatio v w z * (1 + ‖z - w‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity f) ≤
      (B : ℝ) * (∫ z : (EuclideanSpace ℝ ι), (1 + ‖z‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  let ν := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)
  have hv' : Real.toNNReal v ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hv
  have hK : Measurable (fun z => ENNReal.ofReal (endpointRatio v w z)) :=
    (continuous_endpointRatio_z v w).measurable.ennreal_ofReal
  have hmap : ν.map (w + ·) = (stdGaussian (EuclideanSpace ℝ ι)).withDensity
      (fun z => ENNReal.ofReal (endpointRatio v w z)) := by
    simpa only [ν, Real.coe_toNNReal _ hv.le, endpointRatio, gaussianFactor] using
      QD.FollmerDrift.Endpoint.map_add_gaussianVec_eq_withDensity _ hv' w
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  have hcont : Continuous (fun z : (EuclideanSpace ℝ ι) => 1 + ‖z - w‖ ^ 2) := by fun_prop
  have hmeas : Measurable (fun z => (f z).toReal * (1 + ‖z - w‖ ^ 2)) := hfm.mul hcont.measurable
  have heq :
      (∫ z, endpointRatio v w z * (1 + ‖z - w‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity f) =
        ∫ z, (f (w + z)).toReal * (1 + ‖z‖ ^ 2) ∂ν := by
    have h := integral_map (μ := ν) (φ := (w + ·)) (measurable_const_add w).aemeasurable
      hmeas.aestronglyMeasurable
    rw [hmap, integral_withDensity_eq_integral_toReal_smul hK
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
    rw [integral_withDensity_eq_integral_toReal_smul hf
      (ae_of_all _ fun z => (hB z).trans_lt ENNReal.coe_lt_top)]
    simpa only [ENNReal.toReal_ofReal (endpointRatio_nonneg _ _ _), smul_eq_mul,
      add_sub_cancel_left, mul_left_comm] using h
  rw [heq]
  dsimp only [ν]
  have hmShift : Measurable (fun z : (EuclideanSpace ℝ ι) => (f (w + z)).toReal * (1 + ‖z‖ ^ 2)) :=
    (hfm.comp (measurable_const_add w)).mul (by fun_prop)
  rw [QD.FollmerDrift.Endpoint.gaussianVec_eq_map_smul,
    integral_map (measurable_const_smul _).aemeasurable hmShift.aestronglyMeasurable,
    Real.coe_toNNReal _ hv.le, ← integral_const_mul]
  have hm : Integrable (fun z : (EuclideanSpace ℝ ι) => ‖z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) 2 (by norm_num)).integrable_norm_pow'
  have hmajor : Integrable (fun z : (EuclideanSpace ℝ ι) => (B : ℝ) * (1 + ‖z‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_const 1).add hm).const_mul _
  have hb0 (z : (EuclideanSpace ℝ ι)) : (f z).toReal ≤ (B : ℝ) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hB z)
  have hle (z : (EuclideanSpace ℝ ι)) :
      (f (w + Real.sqrt v • z)).toReal * (1 + ‖Real.sqrt v • z‖ ^ 2) ≤
        (B : ℝ) * (1 + ‖z‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v), mul_pow, Real.sq_sqrt hv.le]
    exact mul_le_mul (hb0 _) (add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) hv1) _)
      (by positivity) (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg ENNReal.toReal_nonneg
    (by positivity : 0 ≤ 1 + ‖Real.sqrt v • z‖ ^ 2)) hmajor (ae_of_all _ hle)

private theorem norm_iteratedFDeriv_two_le (g : (EuclideanSpace ℝ ι) → ℝ) (w : (EuclideanSpace ℝ ι)) :
    ‖iteratedFDeriv ℝ 2 g w‖ ≤ ‖fderiv ℝ (fderiv ℝ g) w‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
  exact ((fderiv ℝ (fderiv ℝ g) w (v 0)).le_opNorm (v 1)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) w).le_opNorm (v 0)) (norm_nonneg _))

/-- Uniform spatial and time derivative bounds for a bounded Borel heat input at interior
times up to any cutoff strictly below one. The same constant bounds the real heat density. -/
theorem exists_bound_toReal_heatDensity_derivatives_interior {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {T : ℝ} (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : unitInterval) (w : (EuclideanSpace ℝ ι)), 0 < (t : ℝ) → (t : ℝ) ≤ T →
      let h := fun y => (QD.FollmerDrift.Endpoint.heatDensity f t y).toReal
      ‖h w‖ ≤ C ∧ ‖fderiv ℝ h w‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 h w‖ ≤ C ∧
        ‖deriv (fun u => (QD.FollmerDrift.Endpoint.heatDensity f (projIcc 0 1 zero_le_one u) w).toReal)
          (t : ℝ)‖ ≤ C := by
  let L := (1 - T)⁻¹
  let D := L + L ^ 2 + (Fintype.card ι : ℝ) * L
  let M := ∫ z : (EuclideanSpace ℝ ι), (1 + ‖z‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ ι)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ M := integral_nonneg (by intro; positivity)
  refine ⟨(B : ℝ) + D * ((B : ℝ) * M), by positivity, fun t w ht0 htT => ?_⟩
  have ht : (t : ℝ) ∈ Ioo 0 1 := ⟨ht0, htT.trans_lt hT⟩
  have hv : 0 < 1 - (t : ℝ) := sub_pos.mpr ht.2
  have hInv : (1 - (t : ℝ))⁻¹ ≤ L := inv_anti₀ (sub_pos.mpr hT) (by linarith)
  let μ := (stdGaussian (EuclideanSpace ℝ ι)).withDensity f
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity (lintegral_lt_top_of_bound hB)
  let h := fun y => (QD.FollmerDrift.Endpoint.heatDensity f t y).toReal
  have hfun : h = fun y => ∫ z, endpointRatio (1 - (t : ℝ)) y z ∂μ :=
    funext (heatDensity_toReal_eq_integral_ratio hf ht.2)
  have hd : fderiv ℝ h = fun y => ∫ z, endpointRatioDeriv (1 - (t : ℝ)) y z ∂μ := by
    rw [hfun]
    exact funext fun y => (hasFDerivAt_integral_endpointRatio ht y).fderiv
  have hd' : fderiv ℝ (fderiv ℝ h) w = ∫ z, endpointRatioHessian (1 - (t : ℝ)) w z ∂μ := by
    rw [hd, (hasFDerivAt_integral_endpointRatioDeriv ht w).fderiv]
  have htd : deriv (fun u => (QD.FollmerDrift.Endpoint.heatDensity f (projIcc 0 1 zero_le_one u) w).toReal)
      (t : ℝ) = ∫ z, endpointRatioTime (1 - (t : ℝ)) w z ∂μ := by
    apply HasDerivAt.deriv
    refine (hasDerivAt_integral_endpointRatio (μ := μ) ht w).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu),
      heatDensity_toReal_eq_integral_ratio hf hu.2]
  have hweight := endpointRatio_integrable_weight (μ := μ) ht w
  have hbound := integral_endpointRatio_weight_le hf hB hv (by linarith) w
  have hUpper :
      (∫ z, D * (endpointRatio (1 - (t : ℝ)) w z * (1 + ‖z - w‖ ^ 2)) ∂μ) ≤
        (B : ℝ) + D * ((B : ℝ) * M) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbound hD).trans (le_add_of_nonneg_left B.2)
  have hDeriv (z : (EuclideanSpace ℝ ι)) := bound_endpointRatioDerivatives hv hInv w z
  have hValue : QD.FollmerDrift.Endpoint.heatDensity f t w ≤ (B : ℝ≥0∞) := by
    unfold QD.FollmerDrift.Endpoint.heatDensity
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))
        (fun z => hB (w + z)))
  change ‖h w‖ ≤ _ ∧ ‖fderiv ℝ h w‖ ≤ _ ∧ ‖iteratedFDeriv ℝ 2 h w‖ ≤ _ ∧ _
  refine ⟨?_, ?_, (norm_iteratedFDeriv_two_le h w).trans ?_, ?_⟩
  · dsimp only [h]
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hreal : (QD.FollmerDrift.Endpoint.heatDensity f t w).toReal ≤ (B : ℝ) := by
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hValue
    exact hreal.trans (le_add_of_nonneg_right (by positivity))
  · rw [hd]
    exact (norm_integral_le_of_norm_le (hweight.const_mul D)
      (ae_of_all _ fun z => (hDeriv z).1)).trans hUpper
  · rw [hd']
    exact (norm_integral_le_of_norm_le (hweight.const_mul D)
      (ae_of_all _ fun z => (hDeriv z).2.1)).trans hUpper
  · rw [htd]
    exact (norm_integral_le_of_norm_le (hweight.const_mul D)
      (ae_of_all _ fun z => (hDeriv z).2.2)).trans hUpper

private theorem norm_sub_integral_withDensity_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G]
    {f g : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤) (hgin : (∫⁻ z, g z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    {K : (EuclideanSpace ℝ ι) → G} (hK : Continuous K) {C : ℝ} (hC : ∀ z, ‖K z‖ ≤ C) :
    ‖(∫ z, K z ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity f) -
      (∫ z, K z ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity g)‖ ≤
      C * ∫ z, ‖(f z).toReal - (g z).toReal‖ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hi {h : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hm : Measurable h) (hh : (∫⁻ z, h z ∂γ) ≠ ⊤) :
      Integrable (fun z => (h z).toReal • K z) γ := by
    have hmeas := hm.ennreal_toReal.stronglyMeasurable.smul hK.stronglyMeasurable
    refine ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hh).const_mul C).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_smul, mul_comm C, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hC _) ENNReal.toReal_nonneg
  rw [integral_withDensity_eq_integral_toReal_smul hf (ae_lt_top hf hfin),
    integral_withDensity_eq_integral_toReal_smul hg (ae_lt_top hg hgin),
    ← integral_sub (hi hf hfin) (hi hg hgin)]
  simp_rw [← sub_smul]
  have hfi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hgi := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgin
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hfi.sub hgi).norm.const_mul _) (ae_of_all _ fun z => ?_)
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)


omit [Fintype ι] in
private theorem interior_time (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) : ((p.1 : unitInterval) : ℝ) ∈ Ioo 0 1 :=
  ⟨p.1.2.1, p.1.2.2⟩

private theorem eventually_bound_ratioDeriv {p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in 𝓝 p, ∀ z,
      ‖endpointRatio (1 - ((q.1 : unitInterval) : ℝ)) q.2 z‖ ≤ C ∧
        ‖endpointRatioDeriv (1 - ((q.1 : unitInterval) : ℝ)) q.2 z‖ ≤ C := by
  have hcont : Continuous (fun q : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι)) => (((q.1 : unitInterval) : ℝ), q.2)) := by fun_prop
  obtain ⟨C, hC0, hC⟩ := eventually_bound_endpointRatio
    (p₀ := (((p.1 : unitInterval) : ℝ), p.2)) (interior_time p).1 (interior_time p).2
  exact ⟨C, hC0, (hcont.continuousAt.eventually hC).mono fun _ h z => ⟨(h z).1, (h z).2.1⟩⟩

private theorem fderiv_toReal_heatDensity_eq_integral_ratioDeriv
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) :
    fderiv ℝ (fun y => (QD.FollmerDrift.Endpoint.heatDensity f p.1 y).toReal) p.2 =
      ∫ z, endpointRatioDeriv (1 - ((p.1 : unitInterval) : ℝ)) p.2 z
        ∂(stdGaussian (EuclideanSpace ℝ ι)).withDensity f := by
  let _ := isFiniteMeasure_withDensity hfin
  simp_rw [heatDensity_toReal_eq_integral_ratio hf (interior_time p).2]
  exact (hasFDerivAt_integral_endpointRatio (interior_time p) p.2).fderiv

/-- Gaussian (L^1) convergence of the endpoint densities gives locally uniform
convergence of the real interior heat density and its spatial Fréchet derivative. -/
theorem tendstoLocallyUniformly_toReal_heatDensity_and_fderiv
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) (hfin : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞} (hg : ∀ n, Measurable (g n))
    (hgin : ∀ n, (∫⁻ z, g n z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤)
    (hL1 : Tendsto (fun n => ∫ z, ‖(g n z).toReal - (f z).toReal‖ ∂stdGaussian (EuclideanSpace ℝ ι))
      atTop (𝓝 0)) :
    TendstoLocallyUniformly
      (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) => (QD.FollmerDrift.Endpoint.heatDensity (g n) p.1 p.2).toReal)
      (fun p => (QD.FollmerDrift.Endpoint.heatDensity f p.1 p.2).toReal) atTop ∧
    TendstoLocallyUniformly
      (fun n (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) =>
        fderiv ℝ (fun y => (QD.FollmerDrift.Endpoint.heatDensity (g n) p.1 y).toReal) p.2)
      (fun p => fderiv ℝ (fun y => (QD.FollmerDrift.Endpoint.heatDensity f p.1 y).toReal) p.2) atTop := by
  have hlocal (ε : ℝ) (hε : 0 < ε) (p : (Set.Ioo (0 : unitInterval) 1 × (EuclideanSpace ℝ ι))) :
      ∃ C : ℝ, ∃ U ∈ 𝓝 p,
        (∀ q ∈ U, ∀ z,
          ‖endpointRatio (1 - ((q.1 : unitInterval) : ℝ)) q.2 z‖ ≤ C ∧
            ‖endpointRatioDeriv (1 - ((q.1 : unitInterval) : ℝ)) q.2 z‖ ≤ C) ∧
        (∀ᶠ n in atTop, C * (∫ z, ‖(g n z).toReal - (f z).toReal‖ ∂stdGaussian (EuclideanSpace ℝ ι)) < ε) := by
    obtain ⟨C, _, hC⟩ := eventually_bound_ratioDeriv (p := p)
    refine ⟨C, _, hC, fun q hq => hq, ?_⟩
    have hlim := hL1.const_mul C
    rw [mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds hε)
  constructor
  · rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε p
    obtain ⟨C, U, hU, hK, hb⟩ := hlocal ε hε p
    refine ⟨U, hU, hb.mono fun n hn q hq => ?_⟩
    rw [dist_comm, dist_eq_norm, heatDensity_toReal_eq_integral_ratio (hg n) (interior_time q).2,
      heatDensity_toReal_eq_integral_ratio hf (interior_time q).2]
    exact (norm_sub_integral_withDensity_le (hg n) hf (hgin n) hfin
      (continuous_endpointRatio_z _ _) (fun z => (hK q hq z).1)).trans_lt hn
  · rw [Metric.tendstoLocallyUniformly_iff]
    intro ε hε p
    obtain ⟨C, U, hU, hK, hb⟩ := hlocal ε hε p
    refine ⟨U, hU, hb.mono fun n hn q hq => ?_⟩
    rw [dist_comm, dist_eq_norm, fderiv_toReal_heatDensity_eq_integral_ratioDeriv (hg n) (hgin n),
      fderiv_toReal_heatDensity_eq_integral_ratioDeriv hf hfin]
    exact (norm_sub_integral_withDensity_le (hg n) hf (hgin n) hfin
      (continuous_endpointRatioDeriv_z _ _) (fun z => (hK q hq z).2)).trans_lt hn

end QD.FollmerDrift.Follmer
