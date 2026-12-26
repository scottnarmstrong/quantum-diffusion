module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerHeatEquation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian integration by parts

Integration against the Euclidean Gaussian heat kernel and integration by parts in a spatial
direction.

## Main results

* `integral_gaussianVec_eq_integral_mul_gaussianHeatKernel`: law integrals as Lebesgue ones.
* `integral_fderiv_gaussianVec`: Gaussian integration by parts in one direction.
* `integral_laplacian_gaussianVec`: the summed second-order integration by parts.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal ENNReal ContDiff Laplacian

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- Integration against the law of a centred Gaussian with positive variance is integration
against its Lebesgue heat kernel. -/
theorem integral_gaussianVec_eq_integral_mul_gaussianHeatKernel {v : ℝ} (hv : 0 < v)
    (g : (EuclideanSpace ℝ ι) → ℝ) :
    (∫ x, g x ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)) =
      ∫ x, g x * gaussianHeatKernel v x := by
  rw [gaussianVec_eq_withDensity_gaussianHeatKernel hv,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_gaussianHeatKernel (ι := ι) v).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gaussianHeatKernel_pos hv _).le, smul_eq_mul, mul_comm]

/-- Integrability against a positive-variance Gaussian is equivalent to Lebesgue integrability
after multiplication by its heat kernel. -/
theorem integrable_mul_gaussianHeatKernel_iff {v : ℝ} (hv : 0 < v) {g : (EuclideanSpace ℝ ι) → ℝ} :
    Integrable (fun x => g x * gaussianHeatKernel v x) ↔
      Integrable g (QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)) := by
  rw [gaussianVec_eq_withDensity_gaussianHeatKernel hv,
    integrable_withDensity_iff_integrable_smul'
      (continuous_gaussianHeatKernel (ι := ι) v).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gaussianHeatKernel_pos hv _).le, smul_eq_mul, mul_comm]

/-- Gaussian integration by parts in direction `e`: the mean directional derivative of `g`
equals the mean of `g(x) ⟪x,e⟫ / v` under the Gaussian with variance `v`. The three
integrability hypotheses supply the improper Lebesgue integration by parts. -/
theorem integral_fderiv_gaussianVec {v : ℝ} (hv : 0 < v) (g : (EuclideanSpace ℝ ι) → ℝ) (e : (EuclideanSpace ℝ ι))
    (hd : Differentiable ℝ g)
    (hg : Integrable g (QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)))
    (hg' : Integrable (fun x => fderiv ℝ g x e) (QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)))
    (hgl : Integrable (fun x => g x * (inner ℝ x e / v))
      (QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v))) :
    (∫ x, fderiv ℝ g x e ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)) =
      ∫ x, g x * (inner ℝ x e / v) ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v) := by
  have hKernel (x : (EuclideanSpace ℝ ι)) :
      fderiv ℝ (gaussianHeatKernel v) x e =
        -(inner ℝ x e / v) * gaussianHeatKernel v x := by
    rw [(hasFDerivAt_gaussianHeatKernel v x).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hsign (x : (EuclideanSpace ℝ ι)) : g x * fderiv ℝ (gaussianHeatKernel v) x e =
      -(g x * (inner ℝ x e / v) * gaussianHeatKernel v x) := by rw [hKernel]; ring
  have hfg' : Integrable (fun x => g x * fderiv ℝ (gaussianHeatKernel v) x e) := by
    simp_rw [hsign]
    exact ((integrable_mul_gaussianHeatKernel_iff hv).2 hgl).neg
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((integrable_mul_gaussianHeatKernel_iff hv).2 hg') hfg'
    ((integrable_mul_gaussianHeatKernel_iff hv).2 hg)
    (fun x _ => hd x) (fun x _ => (hasFDerivAt_gaussianHeatKernel v x).differentiableAt)
  simp_rw [hsign] at hparts
  rw [integral_neg] at hparts
  simp_rw [integral_gaussianVec_eq_integral_mul_gaussianHeatKernel hv]
  exact (neg_inj.mp hparts).symm

/-- The centred isotropic Gaussian has a finite moment of every nonnegative integer order. -/
theorem integrable_norm_pow_gaussianVec (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : (EuclideanSpace ℝ ι) => ‖x‖ ^ n) (QD.FollmerDrift.Wiener.gaussianVec ι v) := by
  classical
  rw [QD.FollmerDrift.Wiener.gaussianVec_eq_multivariateGaussian]
  exact (IsGaussian.memLp_id _ (n : ℝ≥0∞) (ENNReal.natCast_ne_top n)).integrable_norm_pow'

private theorem integrable_of_quadratic_bound (v : ℝ≥0) {g : (EuclideanSpace ℝ ι) → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable g (QD.FollmerDrift.Wiener.gaussianVec ι v) :=
  ((integrable_const 1).add (integrable_norm_pow_gaussianVec v 2)).const_mul C
    |>.mono' hg.aestronglyMeasurable (ae_of_all _ hC)

private theorem gaussian_second_directional_derivative {g : (EuclideanSpace ℝ ι) → ℝ} (hg : ContDiff ℝ 2 g)
    {C : ℝ} (h0 : ∀ x, ‖g x‖ ≤ C) (h1 : ∀ x, ‖fderiv ℝ g x‖ ≤ C)
    (h2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) {v : ℝ} (hv : 0 < v) (e : (EuclideanSpace ℝ ι))
    (he : ‖e‖ = 1) :
    let ν := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)
    Integrable (fun x => iteratedFDeriv ℝ 2 g x ![e, e]) ν ∧
    Integrable (fun x => g x * ((inner ℝ x e / v) ^ 2 - v⁻¹)) ν ∧
    (∫ x, iteratedFDeriv ℝ 2 g x ![e, e] ∂ν) =
      ∫ x, g x * ((inner ℝ x e / v) ^ 2 - v⁻¹) ∂ν := by
  let ν := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)
  let L : (EuclideanSpace ℝ ι) →L[ℝ] ℝ := v⁻¹ • innerSL ℝ e
  let dg : (EuclideanSpace ℝ ι) → ℝ := fun x => fderiv ℝ g x e
  have hL (x : (EuclideanSpace ℝ ι)) : L x = inner ℝ x e / v := by
    simp only [L, smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_mul_inv]
    rw [real_inner_comm, mul_comm]
  have hLe : L e = v⁻¹ := by rw [hL, real_inner_self_eq_norm_sq, he, one_pow, one_div]
  have hLnorm : ‖L‖ = v⁻¹ := by
    simp only [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv.le), innerSL_apply_norm, he,
      mul_one]
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (h0 _)
  have hVi : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
  have hLx (x : (EuclideanSpace ℝ ι)) : ‖L x‖ ≤ v⁻¹ * ‖x‖ := by
    simpa only [hLnorm] using L.le_opNorm x
  have hdx (x : (EuclideanSpace ℝ ι)) : ‖dg x‖ ≤ C := by
    simpa only [dg, he, mul_one] using
      ((fderiv ℝ g x).le_opNorm e).trans (mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg e))
  have hgd : ContDiff ℝ 1 dg := (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
    (hg.fderiv_right (m := 1) (by norm_num))
  have hSecond (x : (EuclideanSpace ℝ ι)) : fderiv ℝ dg x e = iteratedFDeriv ℝ 2 g x ![e, e] := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
    have hderiv := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hdiff.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ e) ∘ fderiv ℝ g) x e = _
    rw [hderiv.fderiv]
    rfl
  have hddx (x : (EuclideanSpace ℝ ι)) : ‖fderiv ℝ dg x e‖ ≤ C := by
    rw [hSecond]
    have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![e, e]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he, mul_one]
      using hh.trans (mul_le_mul_of_nonneg_right (h2 x)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hgInt : Integrable g ν :=
    (integrable_const C).mono' hg.continuous.aestronglyMeasurable (ae_of_all _ h0)
  have hdInt : Integrable dg ν :=
    (integrable_const C).mono' hgd.continuous.aestronglyMeasurable (ae_of_all _ hdx)
  have hddInt : Integrable (fun x => fderiv ℝ dg x e) ν :=
    (integrable_const C).mono' ((hgd.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable (ae_of_all _ hddx)
  have hLinearBound {F : (EuclideanSpace ℝ ι) → ℝ} (hF : Continuous F) (hF' : ∀ x, ‖F x‖ ≤ C) :
      Integrable (fun x => F x * L x) ν := by
    refine integrable_of_quadratic_bound _ (hF.mul L.continuous) (C := C * v⁻¹) fun x => ?_
    rw [norm_mul]
    calc
      _ ≤ C * (v⁻¹ * ‖x‖) := mul_le_mul (hF' x) (hLx x) (norm_nonneg _) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [sq_nonneg (‖x‖ - 1 / 2)]) (mul_nonneg hC hVi)
  have hgL : Integrable (fun x => g x * L x) ν := hLinearBound hg.continuous h0
  have hdL : Integrable (fun x => dg x * L x) ν := hLinearBound hgd.continuous hdx
  have hgLL : Integrable (fun x => (g x * L x) * L x) ν := by
    refine integrable_of_quadratic_bound _ ((hg.continuous.mul L.continuous).mul L.continuous)
      (C := C * v⁻¹ ^ 2) fun x => ?_
    simp only [norm_mul]
    calc
      _ ≤ C * (v⁻¹ * ‖x‖) * (v⁻¹ * ‖x‖) :=
        mul_le_mul (mul_le_mul (h0 x) (hLx x) (norm_nonneg _) hC) (hLx x)
          (norm_nonneg _) (by positivity)
      _ = C * v⁻¹ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have hProdDeriv (x : (EuclideanSpace ℝ ι)) :
      fderiv ℝ (fun x => g x * L x) x e = dg x * L x + v⁻¹ * g x := by
    change fderiv ℝ (g * ⇑L) x e = _
    rw [((hg.differentiable (by norm_num) x).hasFDerivAt.mul L.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hLe, dg]
    ring
  have hprodInt : Integrable (fun x => fderiv ℝ (fun y => g y * L y) x e) ν := by
    simp_rw [hProdDeriv]
    exact hdL.add (hgInt.const_mul _)
  have hfirst := integral_fderiv_gaussianVec hv dg e
    (hgd.differentiable (by norm_num)) hdInt hddInt (by simpa only [← hL] using hdL)
  have hlast := integral_fderiv_gaussianVec hv (fun x => g x * L x) e
    ((hg.differentiable (by norm_num)).mul L.differentiable) hgL hprodInt
    (by simpa only [← hL] using hgLL)
  simp_rw [hSecond, ← hL] at hfirst
  simp_rw [hProdDeriv, ← hL] at hlast
  rw [integral_add hdL (hgInt.const_mul _)] at hlast
  have hAlg (x : (EuclideanSpace ℝ ι)) :
      g x * ((inner ℝ x e / v) ^ 2 - v⁻¹) = (g x * L x) * L x - v⁻¹ * g x := by
    rw [← hL]
    ring
  change Integrable _ ν ∧ Integrable _ ν ∧ _
  simp_rw [hAlg]
  refine ⟨by simpa only [hSecond] using hddInt, hgLL.sub (hgInt.const_mul _), ?_⟩
  rw [integral_sub hgLL (hgInt.const_mul _), hfirst, ← hlast]
  ring

/-- Gaussian integration by parts twice, summed over the coordinate directions. The
Gaussian mean of the Laplacian is the mean of the test function times the Gaussian
Laplacian divided by its density. -/
theorem integral_laplacian_gaussianVec {g : (EuclideanSpace ℝ ι) → ℝ} (hg : ContDiff ℝ 2 g) {C : ℝ}
    (h0 : ∀ x, ‖g x‖ ≤ C) (h1 : ∀ x, ‖fderiv ℝ g x‖ ≤ C)
    (h2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) {v : ℝ} (hv : 0 < v) :
    (∫ x, (Laplacian.laplacian g) x ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)) =
      ∫ x, g x * (‖x‖ ^ 2 / v ^ 2 - (Fintype.card ι : ℝ) / v)
        ∂QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v) := by
  let ν := QD.FollmerDrift.Wiener.gaussianVec ι (Real.toNNReal v)
  let b := EuclideanSpace.basisFun ι ℝ
  have hd (i : ι) := gaussian_second_directional_derivative hg h0 h1 h2 hv (b i) (b.norm_eq_one i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b, integral_finsetSum _ fun i _ => (hd i).1]
  have hsum : (∑ i, ∫ x, iteratedFDeriv ℝ 2 g x ![b i, b i] ∂ν) =
      ∑ i, ∫ x, g x * ((inner ℝ x (b i) / v) ^ 2 - v⁻¹) ∂ν :=
    Finset.sum_congr rfl fun i _ => (hd i).2.2
  rw [hsum, ← integral_finsetSum _ fun i _ => (hd i).2.1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [b, EuclideanSpace.inner_basisFun_real]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [div_pow]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  ring

end QD.FollmerDrift.Follmer
