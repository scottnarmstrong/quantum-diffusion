module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.WienerPath
public import QD.Proofs.FollmerDrift.GaussianHeatHeat
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Scaling and shifts of the Gaussian laws `gaussianVec ι v`

Auxiliary Gaussian facts for the heat density `P_{1-t} f` of `QD.FollmerDrift.Endpoint.HeatDensity`.
They are stated for `gaussianVec ι v`, the centred Gaussian law on `EuclideanSpace ℝ ι` with
covariance `v • I` (`QD.FollmerDrift.Wiener.gaussianVec`), and for the standard law
`γ = stdGaussian (EuclideanSpace ℝ ι) = gaussianVec ι 1`.

## Main results

* `gaussianVec_eq_map_smul`: `gaussianVec ι v` is the image of `γ` under `z ↦ √v • z` (proved
  from the characteristic function of `gaussianVec ι v`, a private lemma of this file; the public
  version is `QD.FollmerDrift.Follmer.charFun_gaussianVec`).
* `gaussianVec_eq_map_gaussianPi`: `gaussianVec ι v` is the image of QD.FollmerDrift's `gaussianPi (v • 1)`
  under `WithLp.toLp 2` (the bridge to `QD.FollmerDrift.GaussianHeat.Heat`).
* `map_add_gaussianVec_eq_withDensity`: **the shifted Gaussian has an explicit density against
  the standard Gaussian**. For `v ≠ 0` and `w : ℝ^ι`,
  `(gaussianVec ι v).map (w + ·) = γ.withDensity R` with
  `R z = v^(-d/2) exp(|z|²/2 - |z - w|²/(2v))`, that is the ratio `p_v(z - w) / p_1(z)` of
  Gaussian densities (the density ratio `p_{1-t}(z-w)/p_1(z)`). The
  density is bounded exactly when `v < 1`, or `w = 0` and `v = 1`.
* `pi_withDensity_of_isProbabilityMeasure`, `gaussianReal_eq_withDensity_gaussianReal_zero_one`:
  the product-measure and one-dimensional ingredients (Mathlib has no `Measure.pi` version of
  `withDensity` and no density of a Gaussian against the standard Gaussian).

The densities are taken with respect to the *standard Gaussian* (a probability measure), so the
product formula is a consequence of independence (`lintegral_prod_eq_prod_lintegral_of_indepFun`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift.Endpoint

/-- **Densities of a product measure.** For probability measures `μ i` and Borel densities `g i`
(with σ-finite `μ i`-withDensity), the product of the `g i`-densities has density
`x ↦ ∏ i, g i (x i)` with respect to the product measure. -/
theorem pi_withDensity_of_isProbabilityMeasure {ι : Type*} [Fintype ι] {X : Type*}
    [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ι → X → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    [∀ i, SigmaFinite ((μ i).withDensity (g i))] :
    Measure.pi (fun i => (μ i).withDensity (g i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, g i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : ι → X, (Set.pi Set.univ s).indicator (fun x => ∏ i, g i (x i)) x =
      ∏ i, (s i).indicator (g i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [h1]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → X) => (s i).indicator (g i) (x i))
    (iIndepFun_pi (μ := μ) (X := fun i => (s i).indicator (g i))
      (fun i => ((hg i).indicator (hs i)).aemeasurable))
    (fun i => ((hg i).indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmap : ∫⁻ x, (s i).indicator (g i) (x i) ∂Measure.pi μ =
      ∫⁻ y, (s i).indicator (g i) y ∂μ i := by
    rw [← (measurePreserving_eval μ i).lintegral_comp ((hg i).indicator (hs i))]
  rw [hmap, lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- **A real Gaussian has a density against the standard real Gaussian.** For `v ≠ 0`,
`N(a, v) = N(0, 1).withDensity (x ↦ p_{a,v}(x) / p_{0,1}(x))`. -/
theorem gaussianReal_eq_withDensity_gaussianReal_zero_one (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal a v = (gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal a v x / gaussianPDFReal 0 1 x)) := by
  have hr : Measurable (fun x => ENNReal.ofReal (gaussianPDFReal a v x / gaussianPDFReal 0 1 x)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_gaussianPDFReal a v).div (measurable_gaussianPDFReal 0 1))
  rw [gaussianReal_of_var_ne_zero a hv, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) hr]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
    mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']

/-- The image of a `withDensity` measure under a measurable equivalence. -/
theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ : Measure α) {D : α → ℝ≥0∞} (hD : Measurable D) :
    (μ.withDensity D).map e = (μ.map e).withDensity (D ∘ e.symm) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs (hD.comp e.symm.measurable) e.measurable]
  simp

variable {ι : Type*} [Fintype ι]

/-- **Characteristic function of `gaussianVec ι v`**: `exp(-v |t|² / 2)`. Private: the public
version is `QD.FollmerDrift.Follmer.charFun_gaussianVec` (L49); here it is only used to prove
`gaussianVec_eq_map_smul`. -/
private theorem charFun_gaussianVec (v : ℝ≥0) (t : EuclideanSpace ℝ ι) :
    charFun (gaussianVec ι v) t = Complex.exp (-((v : ℝ) * ‖t‖ ^ 2 / 2 : ℝ)) := by
  unfold gaussianVec
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

/-- **Scaling.** `gaussianVec ι v` is the image of the standard Gaussian law `γ` under
`z ↦ √v • z`. -/
theorem gaussianVec_eq_map_smul (v : ℝ≥0) :
    gaussianVec ι v = (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => (Real.sqrt v) • z) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_gaussianVec, charFun_map_smul, charFun_stdGaussian]
  congr 1
  have h : ((Real.sqrt v * ‖t‖) ^ 2 : ℝ) = v * ‖t‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, h]
  push_cast
  ring

/-- **Bridge to `QD.FollmerDrift.GaussianHeat.Heat`.** `gaussianVec ι v` is the image under `WithLp.toLp 2`
of the Gaussian law `gaussianPi (v • 1)` on `ι → ℝ`. -/
theorem gaussianVec_eq_map_gaussianPi [DecidableEq ι] (v : ℝ≥0) :
    gaussianVec ι v = (QD.FollmerDrift.gaussianPi ((v : ℝ) • (1 : Matrix ι ι ℝ))
      (Matrix.PosSemidef.one.smul v.2)).map (WithLp.toLp 2) := by
  rw [gaussianVec_eq_multivariateGaussian, QD.FollmerDrift.gaussianPi,
    Measure.map_map (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).continuous.measurable]
  have : (WithLp.toLp 2 ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ))) = id := rfl
  rw [this, Measure.map_id]

/-- A shifted `gaussianVec` is the product of the shifted real Gaussians. -/
theorem map_add_gaussianVec_pi (v : ℝ≥0) (w : EuclideanSpace ℝ ι) :
    (gaussianVec ι v).map (fun z => w + z) =
      (Measure.pi fun i => gaussianReal (w i) v).map (WithLp.toLp 2) := by
  unfold gaussianVec
  rw [Measure.map_map (measurable_const_add w) (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable]
  have h : ((fun z => w + z) ∘ WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ (fun (x : ι → ℝ) i => w i + x i) := by
    funext x
    ext i
    simp
  have hs : Measurable (fun (x : ι → ℝ) i => (w i) + x i) :=
    measurable_pi_iff.2 fun i => (measurable_const_add (w i)).comp (measurable_pi_apply i)
  rw [h, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable hs,
    Measure.pi_map_pi (f := fun i x => (w i) + x)
      (fun i => (measurable_const_add (w i)).aemeasurable)]
  congr 2
  funext i
  rw [gaussianReal_map_const_add]
  simp

/-- The ratio of one-dimensional Gaussian densities `p_{a,v}(x) / p_{0,1}(x)`. -/
theorem gaussianPDFReal_div_gaussianPDFReal (a x : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianPDFReal a v x / gaussianPDFReal 0 1 x =
      (Real.sqrt v)⁻¹ * Real.exp (x ^ 2 / 2 - (x - a) ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have h2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h3 : Real.sqrt v ≠ 0 := by positivity
  have : Real.exp (x ^ 2 / 2 - (x - a) ^ 2 / (2 * v)) =
      Real.exp (-(x - a) ^ 2 / (2 * v)) / Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [this]
  field_simp

/-- The product of the coordinatewise density ratios is the explicit Gaussian density ratio. -/
theorem prod_ofReal_gaussianPDFReal_div (v : ℝ≥0) (hv : v ≠ 0) (w z : EuclideanSpace ℝ ι) :
    ∏ i, ENNReal.ofReal (gaussianPDFReal (w i) v (z i) / gaussianPDFReal 0 1 (z i)) =
      ENNReal.ofReal ((Real.sqrt v)⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _))]
  congr 1
  simp_rw [gaussianPDFReal_div_gaussianPDFReal _ _ v hv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_sub_distrib,
    Finset.sum_div, Finset.sum_div]
  simp

/-- **The shifted Gaussian has an explicit density against the standard Gaussian.** For a
nonzero variance `v` and a shift `w`, the image of `gaussianVec ι v` under `z ↦ w + z` has the
density `z ↦ v^(-d/2) exp(|z|²/2 - |z - w|²/(2v))` with respect to `γ = stdGaussian`: this is
`p_v(z - w) / p_1(z)`, the ratio of Gaussian densities. The density is bounded in `z` iff
`v < 1` or `w = 0 ∧ v = 1`; for `v = 1 - t < 1` its supremum is `v^(-d/2) e^{|w|²/(2t)}`
(`gaussianRatio_exponent_le`, `heatDensity_le_mul`). -/
theorem map_add_gaussianVec_eq_withDensity (v : ℝ≥0) (hv : v ≠ 0) (w : EuclideanSpace ℝ ι) :
    (gaussianVec ι v).map (fun z => w + z) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity (fun z => ENNReal.ofReal
        ((Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v)))) := by
  rw [map_add_gaussianVec_pi]
  have hg : ∀ i : ι, Measurable (fun x : ℝ => ENNReal.ofReal
      (gaussianPDFReal (w i) v x / gaussianPDFReal 0 1 x)) := fun i =>
    ENNReal.measurable_ofReal.comp
      ((measurable_gaussianPDFReal _ v).div (measurable_gaussianPDFReal 0 1))
  have h0 : (fun i : ι => gaussianReal (w i) v) = fun i => (gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (w i) v x / gaussianPDFReal 0 1 x)) :=
    funext fun i => gaussianReal_eq_withDensity_gaussianReal_zero_one (w i) hv
  have hsf : ∀ i : ι, SigmaFinite ((gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (gaussianPDFReal (w i) v x / gaussianPDFReal 0 1 x))) :=
    fun i => by
      rw [← gaussianReal_eq_withDensity_gaussianReal_zero_one (w i) hv]
      infer_instance
  rw [h0, pi_withDensity_of_isProbabilityMeasure (fun _ : ι => gaussianReal 0 1) _ hg]
  have hD : Measurable (fun x : ι → ℝ => ∏ i, ENNReal.ofReal
      (gaussianPDFReal (w i) v (x i) / gaussianPDFReal 0 1 (x i))) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  have := map_withDensity_equiv (MeasurableEquiv.toLp 2 (ι → ℝ))
    (Measure.pi fun _ : ι => gaussianReal 0 1) hD
  simp only [MeasurableEquiv.coe_toLp] at this
  rw [this, map_pi_eq_stdGaussian]
  congr 1
  funext z
  exact prod_ofReal_gaussianPDFReal_div v hv w z

end QD.FollmerDrift.Endpoint
