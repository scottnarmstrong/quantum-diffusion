module

public import QD.Defs.M5.Gaussian
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Real and imaginary parts of complex polynomials; finiteness and positivity of `‖p‖_{L²}`

A complex polynomial of standard Gaussians has finite second moment, and a nonzero one has positive second moment
(the Gaussian law charges every open set, and a polynomial vanishing on `ℝ^κ` is zero).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace QD.M5Groups

variable {κ : Type*} [Fintype κ]

/-- The real part of the coefficients. -/
noncomputable def reP (p : MvPolynomial κ ℂ) : MvPolynomial κ ℝ := ∑ m ∈ p.support, monomial m (p.coeff m).re

/-- The imaginary part of the coefficients. -/
noncomputable def imP (p : MvPolynomial κ ℂ) : MvPolynomial κ ℝ := ∑ m ∈ p.support, monomial m (p.coeff m).im

example : reP (0 : MvPolynomial (Fin 1) ℂ) = 0 := by simp [reP]

/-- Evaluation at a real point. -/
noncomputable def evalR (p : MvPolynomial κ ℂ) (x : κ → ℝ) : ℂ := eval (fun i => (x i : ℂ)) p

lemma eval_prod_ofReal (m : κ →₀ ℕ) (x : κ → ℝ) : ∏ i, ((x i : ℂ)) ^ m i = ((∏ i, x i ^ m i : ℝ) : ℂ) := by
  push_cast; rfl

lemma eval_reP (p : MvPolynomial κ ℂ) (x : κ → ℝ) : eval x (reP p) = (evalR p x).re := by
  rw [reP, evalR, map_sum, eval_eq', Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), eval_prod_ofReal, Complex.re_mul_ofReal]

lemma eval_imP (p : MvPolynomial κ ℂ) (x : κ → ℝ) : eval x (imP p) = (evalR p x).im := by
  rw [imP, evalR, map_sum, eval_eq', Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), eval_prod_ofReal, Complex.im_mul_ofReal]

omit [Fintype κ] in
lemma totalDegree_reP_le (p : MvPolynomial κ ℂ) : (reP p).totalDegree ≤ p.totalDegree :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ hm =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hm))

omit [Fintype κ] in
lemma totalDegree_imP_le (p : MvPolynomial κ ℂ) : (imP p).totalDegree ≤ p.totalDegree :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ hm =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hm))

omit [Fintype κ] in
lemma coeff_reP (p : MvPolynomial κ ℂ) (m : κ →₀ ℕ) : (reP p).coeff m = (p.coeff m).re := by
  classical
  rw [reP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, Complex.zero_re]

omit [Fintype κ] in
lemma coeff_imP (p : MvPolynomial κ ℂ) (m : κ →₀ ℕ) : (imP p).coeff m = (p.coeff m).im := by
  classical
  rw [imP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, Complex.zero_im]

/-- A complex polynomial vanishing at every real point is zero. -/
lemma eq_zero_of_evalR_eq_zero {p : MvPolynomial κ ℂ} (h : ∀ x, evalR p x = 0) : p = 0 := by
  have hre : reP p = 0 := MvPolynomial.funext fun x => by rw [eval_reP, h, map_zero, Complex.zero_re]
  have him : imP p = 0 := MvPolynomial.funext fun x => by rw [eval_imP, h, map_zero, Complex.zero_im]
  ext m
  apply Complex.ext
  · rw [← coeff_reP, hre]; simp
  · rw [← coeff_imP, him]; simp

omit [Fintype κ] in
lemma continuous_evalR (p : MvPolynomial κ ℂ) : Continuous (evalR p) := by
  have h1 : Continuous fun x : κ → ℝ => fun i => (x i : ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  exact (MvPolynomial.continuous_eval p).comp h1

lemma measurable_evalR (p : MvPolynomial κ ℂ) : Measurable (evalR p) := (continuous_evalR p).measurable

lemma isProbabilityMeasure_stdGaussianVec : IsProbabilityMeasure (stdGaussianVec κ) := by
  unfold stdGaussianVec; infer_instance

lemma integrable_abs_pow_gaussianReal (n : ℕ) : Integrable (fun y : ℝ => |y| ^ n) (gaussianReal 0 1) := by
  have h : MemLp id ((n : NNReal) : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal _
  rw [ENNReal.coe_natCast] at h
  simpa [Real.norm_eq_abs] using h.integrable_norm_pow'

/-- `|p|²` is integrable: a polynomial of Gaussians has finite second moment. -/
theorem integrable_norm_evalR_sq (p : MvPolynomial κ ℂ) :
    Integrable (fun x => ‖evalR p x‖ ^ 2) (stdGaussianVec κ) := by
  have hP := isProbabilityMeasure_stdGaussianVec (κ := κ)
  set B : (κ → ℝ) → ℝ := fun x => ∑ m ∈ p.support, ‖p.coeff m‖ * ∏ i, |x i| ^ m i
  have hB2 : Integrable (fun x => (p.support.card : ℝ) *
      ∑ m ∈ p.support, ‖p.coeff m‖ ^ 2 * ∏ i, |x i| ^ (2 * m i)) (stdGaussianVec κ) := by
    refine Integrable.const_mul (integrable_finsetSum _ fun m _ => Integrable.const_mul ?_ _) _
    exact Integrable.fintype_prod (f := fun i (y : ℝ) => |y| ^ (2 * m i)) fun i =>
      integrable_abs_pow_gaussianReal _
  refine hB2.mono' ((continuous_norm.comp (continuous_evalR p)).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h1 : ‖evalR p x‖ ≤ B x := by
    rw [evalR, eval_eq']
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
    rw [norm_mul, norm_prod]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have h2 : B x ^ 2 ≤ (p.support.card : ℝ) * ∑ m ∈ p.support, (‖p.coeff m‖ * ∏ i, |x i| ^ m i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖evalR p x‖ ^ 2 ≤ B x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by ring

lemma enorm_rpow_two (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  norm_cast

/-- The second moment as a real integral. -/
lemma lintegral_enorm_sq_eq (p : MvPolynomial κ ℂ) :
    ∫⁻ x, ‖evalR p x‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ = ENNReal.ofReal (∫ x, ‖evalR p x‖ ^ 2 ∂stdGaussianVec κ) := by
  simp_rw [enorm_rpow_two]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_norm_evalR_sq p) (ae_of_all _ fun x => by positivity)).symm

theorem gaussPolyNorm_lt_top (p : MvPolynomial κ ℂ) : gaussPolyNorm p < ⊤ := by
  rw [gaussPolyNorm]
  have := lintegral_enorm_sq_eq p
  simp only [evalR] at this
  rw [this]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

theorem gaussPolyNorm_pos {p : MvPolynomial κ ℂ} (hp : p ≠ 0) : 0 < gaussPolyNorm p := by
  have hG : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    ⟨fun U hU hne h => hU.measure_ne_zero volume hne (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)⟩
  rw [gaussPolyNorm]
  apply ENNReal.rpow_pos_of_nonneg _ (by norm_num)
  rw [pos_iff_ne_zero]
  intro h0
  have hm : Measurable fun x : κ → ℝ => ‖evalR p x‖ₑ ^ (2 : ℝ) := (measurable_evalR p).enorm.pow_const _
  change ∫⁻ x, ‖evalR p x‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ = 0 at h0
  rw [lintegral_eq_zero_iff hm] at h0
  have hae : evalR p =ᵐ[stdGaussianVec κ] fun _ => 0 := by
    filter_upwards [h0] with x hx
    simpa using hx
  have heq : evalR p = fun _ => 0 := by
    unfold stdGaussianVec at hae
    exact (continuous_evalR p).ae_eq_iff_eq _ continuous_const |>.1 hae
  exact hp (eq_zero_of_evalR_eq_zero fun x => congrFun heq x)

end QD.M5Groups
