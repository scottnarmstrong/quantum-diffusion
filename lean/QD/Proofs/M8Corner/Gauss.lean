module

public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Complex.Basic
public import QD.Lib.CornerShared

/-!
# Lemma 13.14: the Gaussian auxiliary rows

Complex Gaussian vectors built from independent standard real Gaussians: second moment, tail, anticoncentration of one linear
form, invariance under complex isometries, and the resampling of a set of coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Matrix

namespace QD.M8Corner

variable {κ ι m n : Type*} [Fintype κ] [Fintype ι] [Fintype m] [Fintype n]

/-- The complex vector of the real noise `g`: entry `j` is `g (j, false) + i g (j, true)`. -/
def cg (g : m × Bool → ℝ) (j : m) : ℂ :=
  (g (j, false) : ℂ) + Complex.I * (g (j, true) : ℂ)

/-- The real coordinates of a complex vector. -/
def reim (x : m → ℂ) (p : m × Bool) : ℝ :=
  if p.2 then (x p.1).im else (x p.1).re

omit [Fintype m] in
lemma cg_reim (x : m → ℂ) : cg (reim x) = x := by
  funext j
  apply Complex.ext <;> simp [cg, reim]

omit [Fintype m] in
lemma reim_cg (g : m × Bool → ℝ) : reim (cg g) = g := by
  funext ⟨j, b⟩
  cases b <;> simp [cg, reim]

lemma isProbabilityMeasure_stdGaussianVec : IsProbabilityMeasure (stdGaussianVec κ) := by
  unfold stdGaussianVec
  infer_instance

/-- A real linear form of independent standard Gaussians is centred Gaussian. -/
lemma map_form (β : κ → ℝ) :
    (stdGaussianVec κ).map (fun g => ∑ i, β i * g i) = gaussianReal 0 (∑ i, β i ^ 2).toNNReal := by
  have h1 : (fun g : κ → ℝ => ∑ i, β i * g i) = (innerSL ℝ (WithLp.toLp 2 β)) ∘ (WithLp.toLp 2) := by
    funext g
    simp [PiLp.inner_apply, mul_comm]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussianVec, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    EuclideanSpace.real_norm_sq_eq]

lemma lintegral_sq_form (β : κ → ℝ) :
    ∫⁻ g, ENNReal.ofReal ((∑ i, β i * g i) ^ 2) ∂stdGaussianVec κ = ENNReal.ofReal (∑ i, β i ^ 2) := by
  have h0 : 0 ≤ ∑ i, β i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 (∑ i, β i ^ 2).toNNReal =
      ∫⁻ g, ENNReal.ofReal ((∑ i, β i * g i) ^ 2) ∂stdGaussianVec κ := by
    rw [← map_form β, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 (∑ i, β i ^ 2).toNNReal) (X := fun x => x)
    aemeasurable_id' integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ h0] at h2
  have h3 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (∑ i, β i ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← h1, ← ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall fun x => sq_nonneg x), ← h2]

/-- The mass of a short interval under a centred Gaussian. -/
lemma gaussianReal_Ioo_le {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal 0 v (Set.Ioo (-r) r) ≤ ENNReal.ofReal (r / √v) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have hb : ∀ x, gaussianPDF 0 v x ≤ ENNReal.ofReal (2 * √v)⁻¹ := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have h2 : 2 * √(v : ℝ) ≤ √(2 * Real.pi * v) := by
      have e : (2 : ℝ) * √v = √(4 * v) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [e]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have h3 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ (√(2 * Real.pi * v))⁻¹ * 1 := by gcongr
      _ ≤ (2 * √v)⁻¹ := by
        rw [mul_one]
        exact inv_anti₀ (by positivity) h2
  rw [gaussianReal_apply 0 hv]
  refine (setLIntegral_mono measurable_const fun x _ => hb x).trans ?_
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-! ### Complex linear forms -/

/-- The real coefficients of the real part of `∑ⱼ αⱼ cg g j`. -/
def reCoeff (α : m → ℂ) (p : m × Bool) : ℝ :=
  if p.2 then -(α p.1).im else (α p.1).re

/-- The real coefficients of the imaginary part of `∑ⱼ αⱼ cg g j`. -/
def imCoeff (α : m → ℂ) (p : m × Bool) : ℝ :=
  if p.2 then (α p.1).re else (α p.1).im

lemma re_form (α : m → ℂ) (g : m × Bool → ℝ) : (∑ j, α j * cg g j).re = ∑ p, reCoeff α p * g p := by
  rw [Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [cg, reCoeff, Complex.mul_re]
  ring

lemma im_form (α : m → ℂ) (g : m × Bool → ℝ) : (∑ j, α j * cg g j).im = ∑ p, imCoeff α p * g p := by
  rw [Complex.im_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [cg, imCoeff, Complex.mul_im]

lemma sum_reCoeff_sq (α : m → ℂ) : ∑ p, reCoeff α p ^ 2 = ∑ j, ‖α j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reCoeff]
  ring

lemma sum_imCoeff_sq (α : m → ℂ) : ∑ p, imCoeff α p ^ 2 = ∑ j, ‖α j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [imCoeff]
  ring

lemma sum_extend_sq {h : ι → m} (hh : Function.Injective h) (α : ι → ℂ) :
    ∑ j, ‖Function.extend h α 0 j‖ ^ 2 = ∑ i, ‖α i‖ ^ 2 := by
  symm
  refine Fintype.sum_of_injective h hh _ _ (fun j hj => ?_) fun i => ?_
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    simp
  · rw [hh.extend_apply]

lemma lintegral_normSq_form {h : ι → m} (hh : Function.Injective h) (α : ι → ℂ) :
    ∫⁻ g, ENNReal.ofReal (‖∑ i, α i * cg g (h i)‖ ^ 2) ∂stdGaussianVec (m × Bool) =
      ENNReal.ofReal (2 * ∑ i, ‖α i‖ ^ 2) := by
  have e : ∀ g : m × Bool → ℝ, ENNReal.ofReal (‖∑ i, α i * cg g (h i)‖ ^ 2) =
      ENNReal.ofReal ((∑ p, reCoeff (Function.extend h α 0) p * g p) ^ 2) +
        ENNReal.ofReal ((∑ p, imCoeff (Function.extend h α 0) p * g p) ^ 2) := by
    intro g
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← re_form, ← im_form, QD.Lib.sum_extend_mul hh α (cg g),
      Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  simp_rw [e]
  have h0 : 0 ≤ ∑ i, ‖α i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [lintegral_add_left (by fun_prop), lintegral_sq_form, lintegral_sq_form, sum_reCoeff_sq, sum_imCoeff_sq,
    sum_extend_sq hh, ← ENNReal.ofReal_add h0 h0, two_mul]

lemma measure_tail_form {h : ι → m} (hh : Function.Injective h) (α : ι → ℂ) {s : ℝ} (hs : 0 < s) :
    stdGaussianVec (m × Bool) {g | s ≤ ‖∑ i, α i * cg g (h i)‖} ≤ ENNReal.ofReal (2 * (∑ i, ‖α i‖ ^ 2) / s ^ 2) := by
  have hm : Measurable fun g : m × Bool → ℝ => ENNReal.ofReal (‖∑ i, α i * cg g (h i)‖ ^ 2) := by
    unfold cg
    fun_prop
  have h1 := mul_meas_ge_le_lintegral (μ := stdGaussianVec (m × Bool)) hm (ENNReal.ofReal (s ^ 2))
  rw [lintegral_normSq_form hh] at h1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun g hg => ?_) _) h1
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.le hg 2)

lemma measure_small_form {h : ι → m} (hh : Function.Injective h) (α : ι → ℂ) (hα : 0 < ∑ i, ‖α i‖ ^ 2) (r : ℝ) :
    stdGaussianVec (m × Bool) {g | |(∑ i, α i * cg g (h i)).re| < r} ≤ ENNReal.ofReal (r / √(∑ i, ‖α i‖ ^ 2)) := by
  have e : {g : m × Bool → ℝ | |(∑ i, α i * cg g (h i)).re| < r} =
      (fun g => ∑ p, reCoeff (Function.extend h α 0) p * g p) ⁻¹' Set.Ioo (-r) r := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo, ← abs_lt, ← re_form, QD.Lib.sum_extend_mul hh α (cg g)]
  rw [e, ← Measure.map_apply (by fun_prop) measurableSet_Ioo, map_form, sum_reCoeff_sq, sum_extend_sq hh]
  have h1 := gaussianReal_Ioo_le (v := (∑ i, ‖α i‖ ^ 2).toNNReal) (by simpa using hα) r
  rwa [Real.coe_toNNReal _ hα.le] at h1

/-! ### Invariance under complex isometries -/

lemma sum_reim_sq (x : m → ℂ) : ∑ p, reim x p ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reim]
  ring

/-- The real linear equivalence between the noise and the complex vector. -/
def cgEquiv : (m × Bool → ℝ) ≃ₗ[ℝ] (m → ℂ) where
  toFun := cg
  invFun := reim
  left_inv := reim_cg
  right_inv := cg_reim
  map_add' g g' := by
    funext j
    simp [cg]
    ring
  map_smul' c g := by
    funext j
    simp [cg, Complex.real_smul]
    ring

/-- A real linear isometry of complex vectors preserves the law of the Gaussian vector. -/
lemma map_isometry (L : (m → ℂ) ≃ₗ[ℝ] (n → ℂ)) (hL : ∀ x, ∑ j, ‖L x j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2) :
    (stdGaussianVec (m × Bool)).map (fun g => reim (L (cg g))) = stdGaussianVec (n × Bool) := by
  set T : (m × Bool → ℝ) ≃ₗ[ℝ] (n × Bool → ℝ) := cgEquiv.trans (L.trans cgEquiv.symm) with hT
  have hn : ∀ g : m × Bool → ℝ, ∑ p, T g p ^ 2 = ∑ p, g p ^ 2 := by
    intro g
    have e : T g = reim (L (cg g)) := rfl
    rw [e, sum_reim_sq, hL, ← sum_reim_sq, reim_cg]
  let e : EuclideanSpace ℝ (m × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (n × Bool) :=
    { (WithLp.linearEquiv 2 ℝ (m × Bool → ℝ)).trans (T.trans (WithLp.linearEquiv 2 ℝ (n × Bool → ℝ)).symm) with
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        exact congrArg Real.sqrt (hn (WithLp.ofLp x)) }
  have h1 : (fun g : m × Bool → ℝ => reim (L (cg g))) = WithLp.ofLp ∘ e ∘ WithLp.toLp 2 := rfl
  have h2 : stdGaussianVec (n × Bool) = (stdGaussian (EuclideanSpace ℝ (n × Bool))).map WithLp.ofLp := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id.symm
  have he : Measurable e := e.continuous.measurable
  rw [h1, h2, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map he (by fun_prop),
    stdGaussianVec, map_pi_eq_stdGaussian, stdGaussian_map]

lemma star_dotProduct_self (y : m → ℂ) : star y ⬝ᵥ y = ((∑ j, ‖y j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun j _ => Complex.conj_mul' (y j)

lemma sum_normSq_mulVec [DecidableEq m] (U : Matrix n m ℂ) (h : Uᴴ * U = 1) (x : m → ℂ) :
    ∑ j, ‖(U *ᵥ x) j‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have h1 : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
  rw [star_dotProduct_self, star_dotProduct_self] at h1
  exact_mod_cast h1

/-! ### Resampling a set of coordinates -/

/-- The noise `g` with the coordinates in `s` replaced by those of `g'`. -/
def merge (s : κ → Prop) [DecidablePred s] (g g' : κ → ℝ) : κ → ℝ :=
  fun i => if s i then g' i else g i

lemma measurePreserving_merge (s : κ → Prop) [DecidablePred s] :
    MeasurePreserving (fun q : (κ → ℝ) × (κ → ℝ) => merge s q.1 q.2)
      ((stdGaussianVec κ).prod (stdGaussianVec κ)) (stdGaussianVec κ) := by
  have hm : Measurable fun q : (κ → ℝ) × (κ → ℝ) => merge s q.1 q.2 := by
    refine Measurable.of_eval fun i => ?_
    unfold merge
    split_ifs <;> fun_prop
  refine ⟨hm, ?_⟩
  unfold stdGaussianVec
  refine (Measure.pi_eq fun t ht => ?_).symm
  have e : (fun q : (κ → ℝ) × (κ → ℝ) => merge s q.1 q.2) ⁻¹' Set.univ.pi t =
      (Set.univ.pi fun i => if s i then Set.univ else t i) ×ˢ (Set.univ.pi fun i => if s i then t i else Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, merge]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> split_ifs at this ⊢ <;> trivial
    · rintro ⟨h1, h2⟩ i
      have h3 := h1 i
      have h4 := h2 i
      split_ifs at h3 h4 ⊢ <;> assumption
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), e, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma measure_resample (s : κ → Prop) [DecidablePred s] {E : Set (κ → ℝ)} (hE : MeasurableSet E) :
    stdGaussianVec κ E = ∫⁻ g, stdGaussianVec κ {g' | merge s g g' ∈ E} ∂stdGaussianVec κ := by
  have := isProbabilityMeasure_stdGaussianVec (κ := κ)
  have h := measurePreserving_merge s
  rw [← h.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (h.measurable hE)]
  rfl

lemma measure_resample_le (s : κ → Prop) [DecidablePred s] {E : Set (κ → ℝ)} (hE : MeasurableSet E) {c : ℝ≥0∞}
    (h : ∀ g, stdGaussianVec κ {g' | merge s g g' ∈ E} ≤ c) : stdGaussianVec κ E ≤ c := by
  have := isProbabilityMeasure_stdGaussianVec (κ := κ)
  rw [measure_resample s hE]
  exact (lintegral_mono h).trans (by simp)

end QD.M8Corner
