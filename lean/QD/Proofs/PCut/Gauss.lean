module

public import QD.Defs.M1.Matrices
public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proposition 15.1, Step 1: Gaussian tails of linear forms and of the bilinear forms of a block

Paper proof of Proposition 15.1: "the real and imaginary parts of `⟨u₁, H_{xy} u₂⟩` are centered Gaussians of variance at
most `C/M`". The blocks are read through `QD.gaussMatOfNoise`; grouping the two entries of each conjugate pair costs a factor of
two.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace QD.PCut

variable {J K : Type*} [Fintype J] [Fintype K]

/-- A linear form of independent standard Gaussians, evaluated at distinct coordinates, has a sub-Gaussian tail. -/
lemma tail_real {e : K → J} (he : Function.Injective e) (c : K → ℝ) {V r : ℝ} (hV : 0 ≤ V) (hc : ∑ k, c k ^ 2 ≤ V)
    (hr : 0 ≤ r) :
    (Measure.pi fun _ : J => gaussianReal 0 1) {g | r ≤ |∑ k, c k * g (e k)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(r ^ 2) / (2 * V))) := by
  set P := Measure.pi fun _ : J => gaussianReal 0 1 with hP
  have hsg : ∀ j : J, HasSubgaussianMGF (fun g : J → ℝ => g j) 1 P := by
    intro j
    refine HasSubgaussianMGF.of_map (Y := fun g : J → ℝ => g j) (X := fun t : ℝ => t)
      (measurable_pi_apply j).aemeasurable ?_
    rw [hP, (measurePreserving_eval (fun _ : J => gaussianReal 0 1) j).map_eq]
    exact ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
      simp only [zero_mul, NNReal.coe_one, one_mul, zero_add] at this ⊢
      exact this.le⟩
  have hind : iIndepFun (fun (j : J) (g : J → ℝ) => g j) P := by
    rw [hP]
    exact iIndepFun_pi (X := fun _ (t : ℝ) => t) fun _ => aemeasurable_id
  have key : ∀ d : K → ℝ, (∑ k, d k ^ 2 ≤ V) →
      P {g | r ≤ ∑ k, d k * g (e k)} ≤ ENNReal.ofReal (Real.exp (-(r ^ 2) / (2 * V))) := by
    intro d hd
    have h1 : iIndepFun (fun (k : K) (g : J → ℝ) => d k * g (e k)) P :=
      (hind.precomp he).comp (fun k (t : ℝ) => d k * t) fun k => measurable_const_mul (d k)
    have h2 := HasSubgaussianMGF.sum_of_iIndepFun h1 (s := Finset.univ) fun k _ => (hsg (e k)).const_mul (d k)
    have h3 : HasSubgaussianMGF (fun g : J → ℝ => ∑ k, d k * g (e k)) ⟨V, hV⟩ P := by
      refine ⟨h2.integrable_exp_mul, fun t => (h2.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
      have h4 : ((∑ k, (⟨d k ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) : ℝ≥0) : ℝ) ≤ V := by
        rw [NNReal.coe_sum]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hd
        exact mul_one (d k ^ 2)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (sq_nonneg t)) zero_le_two
    have h5 := h3.measure_ge_le hr
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h5
  have hsub : {g : J → ℝ | r ≤ |∑ k, c k * g (e k)|} ⊆
      {g | r ≤ ∑ k, c k * g (e k)} ∪ {g | r ≤ ∑ k, (-c k) * g (e k)} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib, Set.mem_union] at hg ⊢
    rcases le_abs'.1 hg with h | h
    · right
      linarith
    · left
      exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (key c hc) (key (fun k => -c k) (by simpa only [neg_sq] using hc))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact congrArg ENNReal.ofReal (two_mul _).symm

/-- The same for complex coefficients, applied to the real and imaginary parts. -/
lemma tail_complex {e : K → J} (he : Function.Injective e) (a : K → ℂ) {V r : ℝ} (hV : 0 ≤ V)
    (ha : ∑ k, ‖a k‖ ^ 2 ≤ V) (hr : 0 ≤ r) :
    (Measure.pi fun _ : J => gaussianReal 0 1) {g | r ≤ ‖∑ k, a k * (g (e k) : ℂ)‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(r ^ 2) / (4 * V))) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsub : {g : J → ℝ | r ≤ ‖∑ k, a k * (g (e k) : ℂ)‖} ⊆
      {g | r / √2 ≤ |∑ k, (a k).re * g (e k)|} ∪ {g | r / √2 ≤ |∑ k, (a k).im * g (e k)|} := by
    intro g hg
    have hre : (∑ k, a k * (g (e k) : ℂ)).re = ∑ k, (a k).re * g (e k) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.re_mul_ofReal _ _
    have him : (∑ k, a k * (g (e k) : ℂ)).im = ∑ k, (a k).im * g (e k) := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.im_mul_ofReal _ _
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hg
    have h3 := Complex.norm_le_sqrt_two_mul_max (∑ k, a k * (g (e k) : ℂ))
    rw [hre, him] at h3
    have h4 := mul_lt_mul_of_pos_left (max_lt h.1 h.2) h2
    rw [mul_div_cancel₀ _ h2.ne'] at h4
    linarith
  have hexp : -((r / √2) ^ 2) / (2 * V) = -(r ^ 2) / (4 * V) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have h1 := tail_real he (fun k => (a k).re) hV (le_trans (Finset.sum_le_sum fun k _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (a k).im]) ha) (div_nonneg hr h2.le)
  have h5 := tail_real he (fun k => (a k).im) hV (le_trans (Finset.sum_le_sum fun k _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (a k).re]) ha) (div_nonneg hr h2.le)
  rw [hexp] at h1 h5
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h5).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [DecidableEq σ] in
/-- The bilinear form of a block of the Gaussian matrix with standard deviations at most `M^{-1/2}`. -/
lemma tail_block (hM : 0 < M) (sd : σ × Fin M → σ × Fin M → ℝ) (hsd : ∀ a b, sd a b ^ 2 ≤ 1 / M) (x y : σ)
    (u w : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : (σ × Fin M) × (σ × Fin M) => gaussianReal 0 1)
        {g | t ≤ ‖inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (block (gaussMatOfNoise sd g) x y) w)‖} ≤
      ENNReal.ofReal (8 * Real.exp (-(M * t ^ 2 / 8))) := by
  set P := Measure.pi fun _ : (σ × Fin M) × (σ × Fin M) => gaussianReal 0 1
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set z : Fin M × Fin M → ℂ := fun k => conj (u k.1) * w k.2 with hz
  set d : Fin M × Fin M → ℝ := fun k => sd (x, k.1) (y, k.2) / 2 with hd
  set e₁ : Fin M × Fin M → (σ × Fin M) × (σ × Fin M) := fun k => ((x, k.1), (y, k.2))
  set e₂ : Fin M × Fin M → (σ × Fin M) × (σ × Fin M) := fun k => ((y, k.2), (x, k.1))
  have he₁ : Function.Injective e₁ := fun k l h => by
    simp only [e₁, Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.2
  have he₂ : Function.Injective e₂ := fun k l h => by
    simp only [e₂, Prod.mk.injEq] at h
    exact Prod.ext h.2.2 h.1.2
  set a₁ : Fin M × Fin M → ℂ := fun k => ((d k : ℝ) : ℂ) * (1 + Complex.I) * z k
  set a₂ : Fin M × Fin M → ℂ := fun k => ((d k : ℝ) : ℂ) * (1 - Complex.I) * z k
  have hform : ∀ g : (σ × Fin M) × (σ × Fin M) → ℝ,
      inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (block (gaussMatOfNoise sd g) x y) w) =
        (∑ k, a₁ k * (g (e₁ k) : ℂ)) + ∑ k, a₂ k * (g (e₂ k) : ℂ) := by
    intro g
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o' _ => ?_
    simp only [block, gaussMatOfNoise, a₁, a₂, d, z, e₁, e₂]
    push_cast
    ring
  have hz2 : ∑ k, ‖z k‖ ^ 2 = 1 := by
    have h1 : ∀ v : EuclideanSpace ℂ (Fin M), ‖v‖ = 1 → ∑ o, ‖v o‖ ^ 2 = 1 := fun v hv => by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    simp only [hz, norm_mul, RCLike.norm_conj, mul_pow]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h1 w hw, mul_one, h1 u hu]
  have hbound : ∀ q : ℂ, ‖q‖ ^ 2 = 2 →
      ∑ k, ‖((d k : ℝ) : ℂ) * q * z k‖ ^ 2 ≤ 1 / (2 * M) := by
    intro q hq
    have h1 : ∀ k, ‖((d k : ℝ) : ℂ) * q * z k‖ ^ 2 ≤ 1 / (2 * M) * ‖z k‖ ^ 2 := by
      intro k
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := hsd (x, k.1) (y, k.2)
      calc d k ^ 2 * 2 = sd (x, k.1) (y, k.2) ^ 2 / 2 := by
            simp only [hd]
            ring
        _ ≤ (1 / (M : ℝ)) / 2 := div_le_div_of_nonneg_right this zero_le_two
        _ = 1 / (2 * (M : ℝ)) := by ring
    refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
    rw [← Finset.mul_sum, hz2, mul_one]
  have hq1 : ‖(1 + Complex.I)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hq2 : ‖(1 - Complex.I)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hsub : {g | t ≤ ‖inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (block (gaussMatOfNoise sd g) x y) w)‖} ⊆
      {g | t / 2 ≤ ‖∑ k, a₁ k * (g (e₁ k) : ℂ)‖} ∪ {g | t / 2 ≤ ‖∑ k, a₂ k * (g (e₂ k) : ℂ)‖} := by
    intro g hg
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hg
    rw [hform g] at hg
    have := norm_add_le (∑ k, a₁ k * (g (e₁ k) : ℂ)) (∑ k, a₂ k * (g (e₂ k) : ℂ))
    linarith [h.1, h.2]
  have hV : (0 : ℝ) ≤ 1 / (2 * M) := by positivity
  have h1 := tail_complex he₁ a₁ hV (hbound _ hq1) (div_nonneg ht zero_le_two)
  have h2 := tail_complex he₂ a₂ hV (hbound _ hq2) (div_nonneg ht zero_le_two)
  have hexp : -((t / 2) ^ 2) / (4 * (1 / (2 * (M : ℝ)))) = -(M * t ^ 2 / 8) := by
    field_simp
    ring
  rw [hexp] at h1 h2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QD.PCut
