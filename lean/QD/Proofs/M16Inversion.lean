module

public import QD.Statements.M17.M16Inversion
public import QD.Statements.M11.PHomog
public import QD.Lib.DecayingSolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 21.2 (Time inversion): the proof

The input `QD.PHomog.Stmt` is not used: the
statement is about every positive semidefinite matrix `D`.

* `integral_exp_fhat`: Fourier inversion of the test in the normalization of `QD.fourierR3`.
* `heat_eq`: the heat flow by its Fourier multiplier `e^{-s ξᵀDξ}` (characteristic function of the Gaussian, Fubini).
* `rowSolution_eq_laplace`: "the Laplace transform of the heat flow gives `Ψ_f = 2∫₀^∞ e^{-2κs} h_f(s) ds`".
* `integrable_side`: "Integration in `θ, θ'` gives the pairing of the transforms at `ϖ = r²δ(t ∓ s)`".
* `proof`: the change of variables.
-/

public section

open MeasureTheory Complex Set
open scoped Matrix ContDiff FourierTransform RealInnerProductSpace

namespace QD.M16Inversion

variable {D : Matrix (Fin 3) (Fin 3) ℝ} {f : R3 → ℝ}

/-! ### The transform of the test -/

/-- `f̂` for the real test `f`. -/
noncomputable def fhat (f : R3 → ℝ) (ξ : R3) : ℂ :=
  fourierR3 (fun x => (f x : ℂ)) ξ

lemma quadForm_nonneg_of_posSemidef (hD : D.PosSemidef) (ξ : R3) : 0 ≤ quadForm D ξ := by
  simpa [quadForm] using hD.dotProduct_mulVec_nonneg ξ.ofLp

lemma integrable_fhat (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fhat f) ∧ Continuous (fhat f) := by
  have hg : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  set F : SchwartzMap R3 ℂ := hgc.toSchwartzMap hg with hF
  have e : fhat f = fun ξ => (𝓕 F) ((2 * Real.pi)⁻¹ • ξ) := by
    funext ξ
    rw [fhat, QD.Lib.DecayingSolution.fourierR3_eq, SchwartzMap.fourier_coe]
    rfl
  rw [e]
  exact ⟨(𝓕 F).integrable.comp_smul (by positivity), (𝓕 F).continuous.comp (continuous_const_smul _)⟩

/-- Fourier inversion: `∫ e^{iξ·x} f̂(ξ) dξ = (2π)³ f(x)`. -/
lemma integral_exp_fhat (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : R3) :
    ∫ ξ, cexp (I * (inner ℝ ξ x : ℂ)) * fhat f ξ = ((2 * Real.pi) ^ 3 : ℂ) * f x := by
  have hg : ContDiff ℝ ∞ (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport (fun x => (f x : ℂ)) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  set F : SchwartzMap R3 ℂ := hgc.toSchwartzMap hg with hF
  have hinv : 𝓕 (𝓕 (fun x => (f x : ℂ))) (-x) = (f x : ℂ) := by
    have h1 : FourierTransformInv.fourierInv (𝓕 F) = F := FourierTransform.fourierInv_fourier_eq F
    have h2 := congrArg (fun u : SchwartzMap R3 ℂ => u x) h1
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe] at h2
    exact h2
  set H : R3 → ℂ := fun w => (Real.fourierChar (-⟪w, -x⟫) : ℂ) * 𝓕 (fun x => (f x : ℂ)) w with hH
  have e : ∀ ξ : R3, cexp (I * (inner ℝ ξ x : ℂ)) * fhat f ξ = H ((2 * Real.pi)⁻¹ • ξ) := by
    intro ξ
    have h1 : (Real.fourierChar (-⟪(2 * Real.pi)⁻¹ • ξ, -x⟫) : ℂ) = cexp (I * (inner ℝ ξ x : ℂ)) := by
      rw [Real.fourierChar_apply, inner_neg_right, neg_neg, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
    simp only [hH, h1, fhat, QD.Lib.DecayingSolution.fourierR3_eq]
  have h3 : ∫ w, H w = (f x : ℂ) := by
    rw [← hinv, Real.fourier_eq]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall e), Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Complex.real_smul, h3]
  push_cast
  rfl

/-! ### The heat flow -/

/-- The heat flow by its Fourier multiplier; for `s ≥ 0` it is `QD.heatFlow`. -/
noncomputable def heat (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (u : R3) (s : ℝ) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ ξ, cexp (I * (inner ℝ ξ u : ℂ)) * fhat f ξ * cexp (-((|s| * quadForm D ξ : ℝ) : ℂ))

/-- A bound for `heat`. -/
noncomputable def heatBound (f : R3 → ℝ) : ℝ :=
  ‖((2 * Real.pi) ^ 3 : ℂ)⁻¹‖ * ∫ ξ, ‖fhat f ξ‖

lemma norm_heat_integrand (hD : D.PosSemidef) (u ξ : R3) (s : ℝ) :
    ‖cexp (I * (inner ℝ ξ u : ℂ)) * fhat f ξ * cexp (-((|s| * quadForm D ξ : ℝ) : ℂ))‖ ≤ ‖fhat f ξ‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (mul_nonneg (abs_nonneg s) (quadForm_nonneg_of_posSemidef hD ξ))

lemma norm_heat_le (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) (s : ℝ) :
    ‖heat D f u s‖ ≤ heatBound f := by
  rw [heat, norm_mul, heatBound]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_integral_le_of_norm_le (integrable_fhat hf hc).1.norm
    (Filter.Eventually.of_forall fun ξ => norm_heat_integrand hD u ξ s)

lemma continuous_heat (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) :
    Continuous (heat D f u) := by
  have hq := QD.Lib.DecayingSolution.continuous_quadForm D
  have hF := (integrable_fhat hf hc).2
  refine continuous_const.mul (continuous_of_dominated (bound := fun ξ => ‖fhat f ξ‖) (fun s => ?_)
    (fun s => Filter.Eventually.of_forall fun ξ => norm_heat_integrand hD u ξ s) (integrable_fhat hf hc).1.norm
    (Filter.Eventually.of_forall fun ξ => by fun_prop))
  exact (Continuous.aestronglyMeasurable (by fun_prop))

lemma heat_eq (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) {s : ℝ}
    (hs : 0 ≤ s) : heat D f u s = (heatFlow D f s u : ℂ) := by
  have hS : ((2 * s) • D).PosSemidef := hD.smul (by positivity)
  have hF := integrable_fhat hf hc
  set N : Measure R3 := gaussianLaw 0 ((2 * s) • D) with hN
  have hNp : IsProbabilityMeasure N := by
    rw [hN, gaussianLaw]
    infer_instance
  set K : R3 → R3 → ℂ := fun y ξ => cexp (I * (inner ℝ ξ (u - y) : ℂ)) * fhat f ξ with hK
  have hKint : Integrable (Function.uncurry K) (N.prod volume) := by
    refine (hF.1.norm.comp_snd N).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h2 := hF.2
      exact Continuous.aestronglyMeasurable (by simp only [hK, Function.uncurry_def]; fun_prop)
    · simp only [hK, Function.uncurry_def]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hchar : ∀ ξ : R3, ∫ y, K y ξ ∂N =
      cexp (I * (inner ℝ ξ u : ℂ)) * fhat f ξ * cexp (-((|s| * quadForm D ξ : ℝ) : ℂ)) := by
    intro ξ
    have e : ∀ y, K y ξ = cexp (I * (inner ℝ ξ u : ℂ)) * fhat f ξ * cexp ((inner ℝ y (-ξ) : ℂ) * I) := by
      intro y
      have : cexp (I * (inner ℝ ξ (u - y) : ℂ)) =
          cexp (I * (inner ℝ ξ u : ℂ)) * cexp ((inner ℝ y (-ξ) : ℂ) * I) := by
        rw [← Complex.exp_add, inner_sub_right, inner_neg_right, real_inner_comm ξ y]
        push_cast
        ring_nf
      simp only [hK, this]
      ring
    have h1 : ∫ y, cexp ((inner ℝ y (-ξ) : ℂ) * I) ∂N = cexp (-((|s| * quadForm D ξ : ℝ) : ℂ)) := by
      rw [← charFun_apply, hN, gaussianLaw, ProbabilityTheory.charFun_multivariateGaussian hS]
      congr 1
      have h2 : (-ξ).ofLp ⬝ᵥ ((2 * s) • D) *ᵥ (-ξ).ofLp = 2 * s * quadForm D ξ := by
        simp only [quadForm, WithLp.ofLp_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_neg, neg_neg]
      rw [h2, inner_zero_right, abs_of_nonneg hs]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul, h1]
  have hinv : ∀ y, (f (u - y) : ℂ) = ((2 * Real.pi) ^ 3 : ℂ)⁻¹ * ∫ ξ, K y ξ := by
    intro y
    rw [hK, integral_exp_fhat hf hc, inv_mul_cancel_left₀]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  rw [heatFlow, ← hN, ← integral_complex_ofReal, integral_congr_ae (Filter.Eventually.of_forall hinv),
    integral_const_mul, integral_integral_swap hKint, heat]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ξ => (hchar ξ).symm))

/-! ### The Laplace transform (proof of Lemma 21.2) -/

lemma integrableOn_exp_Ioi {b : ℝ} (hb : 0 < b) : Integrable (fun s => Real.exp (-b * s)) (volume.restrict (Ioi 0)) :=
  exp_neg_integrableOn_Ioi 0 hb

lemma rowSolution_eq_laplace (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) {κ : ℂ}
    (hκ : 0 < κ.re) : rowSolution D κ f u = 2 * ∫ s in Ioi (0 : ℝ), cexp (-(2 * κ * s)) * heat D f u s := by
  have hF := integrable_fhat hf hc
  have hq := QD.Lib.DecayingSolution.continuous_quadForm D
  set A : R3 → ℂ := fun ξ => cexp (I * (inner ℝ ξ u : ℂ)) * fhat f ξ with hA
  set K : ℝ → R3 → ℂ := fun s ξ => cexp (-(2 * κ * s)) * (A ξ * cexp (-((|s| * quadForm D ξ : ℝ) : ℂ))) with hK
  have hKint : Integrable (Function.uncurry K) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrableOn_exp_Ioi (b := 2 * κ.re) (by positivity)).mul_prod hF.1.norm).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have h2 := hF.2
      exact Continuous.aestronglyMeasurable (by simp only [hK, hA, Function.uncurry_def]; fun_prop)
    · have e : ‖cexp (-(2 * κ * p.1))‖ = Real.exp (-(2 * κ.re) * p.1) := by
        rw [Complex.norm_exp]
        congr 1
        simp
      simp only [hK, hA, Function.uncurry_def]
      rw [norm_mul, e]
      exact mul_le_mul_of_nonneg_left (norm_heat_integrand hD u p.2 p.1) (Real.exp_nonneg _)
  have hs : ∀ ξ : R3, ∫ s in Ioi (0 : ℝ), K s ξ = A ξ / (2 * κ + (quadForm D ξ : ℂ)) := by
    intro ξ
    have hre : (-(2 * κ + (quadForm D ξ : ℂ))).re < 0 := by
      have := quadForm_nonneg_of_posSemidef hD ξ
      simp only [neg_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
      linarith
    have e : EqOn (fun s : ℝ => K s ξ) (fun s : ℝ => A ξ * cexp (-(2 * κ + (quadForm D ξ : ℂ)) * s)) (Ioi 0) := by
      intro s hs
      have : cexp (-(2 * κ + (quadForm D ξ : ℂ)) * s) =
          cexp (-(2 * κ * s)) * cexp (-((|s| * quadForm D ξ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, abs_of_pos (mem_Ioi.1 hs)]
        push_cast
        ring_nf
      simp only [hK, this]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_exp_mul_complex_Ioi hre,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, mul_one_div]
  have h1 : ∫ s in Ioi (0 : ℝ), cexp (-(2 * κ * s)) * heat D f u s =
      ((2 * Real.pi) ^ 3 : ℂ)⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ ξ, K s ξ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp only [hK, hA, heat, integral_const_mul]
    ring
  rw [h1, integral_integral_swap hKint, integral_congr_ae (Filter.Eventually.of_forall hs), rowSolution,
    mul_left_comm, ← integral_const_mul 2]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
  have e : κ + ((quadForm D ξ / 2 : ℝ) : ℂ) = (2 * κ + (quadForm D ξ : ℂ)) / 2 := by
    push_cast
    ring
  change A ξ / (κ + ((quadForm D ξ / 2 : ℝ) : ℂ)) = 2 * (A ξ / (2 * κ + (quadForm D ξ : ℂ)))
  rw [e, div_div_eq_mul_div, mul_comm (A ξ), mul_div_assoc]

/-! ### One order of the spectral parameters (proof of Lemma 21.2) -/

/-- The weight `e^{-2r²ηs} h_f(s)`. -/
noncomputable def weight (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (u : R3) (r η s : ℝ) : ℂ :=
  (Real.exp (-(2 * r ^ 2 * η) * s) : ℂ) * heat D f u s

lemma norm_weight_le (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) (r η s : ℝ) :
    ‖weight D f u r η s‖ ≤ Real.exp (-(2 * r ^ 2 * η) * s) * heatBound f := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_heat_le hD hf hc u s) (Real.exp_nonneg _)

lemma continuous_weight (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) (r η : ℝ) :
    Continuous (weight D f u r η) := by
  have h := continuous_heat hD hf hc u
  unfold weight
  fun_prop

/-- The transform of the pairing in `(θ, θ')` at the frequency `ϖ`. -/
noncomputable def pairT (B : ℝ × ℝ → ℂ) (ϖ : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, cexp (I * ((ϖ * (p.2 - p.1) : ℝ) : ℂ)) * B p

lemma continuous_pairT {B : ℝ × ℝ → ℂ} (hB : Integrable B) (hBc : Continuous B) : Continuous (pairT B) := by
  refine continuous_of_dominated (bound := fun p => ‖B p‖) (fun ϖ => ?_)
    (fun ϖ => Filter.Eventually.of_forall fun p => ?_) hB.norm (Filter.Eventually.of_forall fun p => by fun_prop)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

lemma norm_pairT_le (B : ℝ × ℝ → ℂ) (ϖ : ℝ) : ‖pairT B ϖ‖ ≤ ∫ p, ‖B p‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

lemma integrable_side (hD : D.PosSemidef) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (u : R3) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) {B : ℝ × ℝ → ℂ} (hB : Integrable B) (hBc : Continuous B) (δ t σ : ℝ)
    (Ψ : ℝ × ℝ → ℂ)
    (hΨ : ∀ p, Ψ p = rowSolution D ((r ^ 2 * η : ℝ) - I * ((σ * (r ^ 2 * δ / 2 * (p.1 - p.2)) : ℝ) : ℂ)) f u) :
    Integrable (fun p => cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * B p * Ψ p) ∧
      ∫ p, cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * B p * Ψ p =
        2 * ∫ s in Ioi (0 : ℝ), weight D f u r η s * pairT B (r ^ 2 * δ * (t - σ * s)) := by
  set K : ℝ × ℝ → ℝ → ℂ := fun p s =>
    weight D f u r η s * (cexp (I * ((r ^ 2 * δ * (t - σ * s) * (p.2 - p.1) : ℝ) : ℂ)) * B p) with hK
  have hKint : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hw := continuous_weight hD hf hc u r η
    refine (hB.norm.mul_prod
      ((integrableOn_exp_Ioi (b := 2 * r ^ 2 * η) (by positivity)).mul_const (heatBound f))).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by simp only [hK, Function.uncurry_def]; fun_prop)
    · simp only [hK, Function.uncurry_def]
      rw [norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_weight_le hD hf hc u r η p.2) (norm_nonneg _)
  have hpt : ∀ p : ℝ × ℝ, cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * B p * Ψ p =
      2 * ∫ s in Ioi (0 : ℝ), K p s := by
    intro p
    have hre : 0 < (((r ^ 2 * η : ℝ) : ℂ) - I * ((σ * (r ^ 2 * δ / 2 * (p.1 - p.2)) : ℝ) : ℂ)).re := by
      rw [sub_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, sub_zero]
      positivity
    rw [hΨ, rowSolution_eq_laplace hD hf hc u hre, mul_left_comm, ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))
    have e : cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) *
        cexp (-(2 * (((r ^ 2 * η : ℝ) : ℂ) - I * ((σ * (r ^ 2 * δ / 2 * (p.1 - p.2)) : ℝ) : ℂ)) * s)) =
        (Real.exp (-(2 * r ^ 2 * η) * s) : ℂ) *
          cexp (I * ((r ^ 2 * δ * (t - σ * s) * (p.2 - p.1) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hK, weight]
    linear_combination (B p * heat D f u s) * e
  refine ⟨?_, ?_⟩
  · exact (hKint.integral_prod_left.const_mul 2).congr (Filter.Eventually.of_forall fun p => (hpt p).symm)
  · rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, integral_integral_swap hKint]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))
    simp only [hK, integral_const_mul, pairT]

/-! ### The pairing of the vector functions -/

/-- The `j`-th component of the transform is the transform of the `j`-th component, which is integrable. -/
lemma fourierR_component {m : ℕ} {w : ℝ → (Fin m → ℂ)} (h : Continuous w) (c : HasCompactSupport w) (ϖ : ℝ)
    (j : Fin m) :
    Integrable (fun θ : ℝ => cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w θ j) ∧
      fourierR w ϖ j = ∫ θ : ℝ, cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w θ j := by
  have hj : ∀ k : Fin m, Integrable fun θ : ℝ => cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w θ k := by
    intro k
    have hk : HasCompactSupport fun θ => w θ k := c.comp_left (g := fun v : Fin m → ℂ => v k) rfl
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hk.mul_left
  refine ⟨hj j, ?_⟩
  rw [fourierR, eval_integral]
  · rfl
  · exact hj

lemma integral_phase_pairing {m : ℕ} {w₁ w₂ : ℝ → (Fin m → ℂ)} (h1 : Continuous w₁) (c1 : HasCompactSupport w₁)
    (h2 : Continuous w₂) (c2 : HasCompactSupport w₂) (T : Matrix (Fin m) (Fin m) ℂ) (ϖ : ℝ) :
    pairT (fun p => star (w₂ p.2) ⬝ᵥ (T *ᵥ w₁ p.1)) ϖ = star (fourierR w₂ ϖ) ⬝ᵥ (T *ᵥ fourierR w₁ ϖ) := by
  have hai := fun j => (fourierR_component h1 c1 ϖ j).1
  have hbi : ∀ i, Integrable fun θ : ℝ => star (cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w₂ θ i) := fun i =>
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (fourierR_component h2 c2 ϖ i).1
  have hpt : ∀ p : ℝ × ℝ, cexp (I * ((ϖ * (p.2 - p.1) : ℝ) : ℂ)) * (star (w₂ p.2) ⬝ᵥ (T *ᵥ w₁ p.1)) =
      ∑ i, ∑ j, T i j * ((cexp (-(I * (ϖ : ℂ) * (p.1 : ℂ))) * w₁ p.1 j) *
        star (cexp (-(I * (ϖ : ℂ) * (p.2 : ℂ))) * w₂ p.2 i)) := by
    intro p
    have e : cexp (I * ((ϖ * (p.2 - p.1) : ℝ) : ℂ)) =
        cexp (-(I * (ϖ : ℂ) * (p.1 : ℂ))) * star (cexp (-(I * (ϖ : ℂ) * (p.2 : ℂ)))) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_neg, map_mul, conj_I, conj_ofReal]
      push_cast
      ring
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [e, star_mul', Pi.star_apply]
    ring
  have hsum : ∀ i j, Integrable (fun p : ℝ × ℝ => T i j * ((cexp (-(I * (ϖ : ℂ) * (p.1 : ℂ))) * w₁ p.1 j) *
      star (cexp (-(I * (ϖ : ℂ) * (p.2 : ℂ))) * w₂ p.2 i))) := fun i j =>
    ((hai j).mul_prod (hbi i)).const_mul _
  have hval : ∀ i j, ∫ p : ℝ × ℝ, T i j * ((cexp (-(I * (ϖ : ℂ) * (p.1 : ℂ))) * w₁ p.1 j) *
      star (cexp (-(I * (ϖ : ℂ) * (p.2 : ℂ))) * w₂ p.2 i)) =
      T i j * (fourierR w₁ ϖ j * star (fourierR w₂ ϖ i)) := by
    intro i j
    rw [integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun θ : ℝ => cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w₁ θ j)
        (fun θ : ℝ => star (cexp (-(I * (ϖ : ℂ) * (θ : ℂ))) * w₂ θ i)),
      (fourierR_component h1 c1 ϖ j).2, (fourierR_component h2 c2 ϖ i).2]
    simp only [Complex.star_def, integral_conj]
  rw [pairT, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hsum i j]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hsum i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hval, Pi.star_apply]
  ring

/-! ### The change of variables (proof of Lemma 21.2) -/

lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) : Integrable fun x : ℝ => Real.exp (-c * |x|) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_comp_abs (f := fun x => Real.exp (-c * x)), integral_exp_mul_Ioi (neg_lt_zero.2 hc), mul_zero,
    Real.exp_zero, neg_div_neg_eq]
  positivity

/-- The two half lines of frequencies, `ϖ = a(t ∓ s)` with `s > 0`, cover the line. -/
lemma integral_two_sides {E G : ℝ → ℂ} {a t : ℝ} (ha : 0 < a)
    (hi : Integrable fun ϖ => E |t - ϖ / a| * G ϖ) :
    ∫ ϖ, E |t - ϖ / a| * G ϖ =
      (a : ℂ) * ((∫ s in Ioi (0 : ℝ), E s * G (a * (t - s))) + ∫ s in Ioi (0 : ℝ), E s * G (a * (t + s))) := by
  set φ : ℝ → ℂ := fun x => E |x| * G (a * (t - x)) with hφ
  have e : ∀ x, E |t - a * (t - x) / a| * G (a * (t - x)) = φ x := by
    intro x
    rw [mul_div_cancel_left₀ _ ha.ne', sub_sub_cancel]
  have hφi : Integrable φ := by
    have h1 := (hi.comp_mul_left' ha.ne').comp_sub_left t
    exact h1.congr (Filter.Eventually.of_forall e)
  have h1 : ∫ x, φ x = a⁻¹ • ∫ ϖ, E |t - ϖ / a| * G ϖ := by
    rw [← abs_of_pos (inv_pos.2 ha), ← Measure.integral_comp_mul_left (fun ϖ => E |t - ϖ / a| * G ϖ) a,
      ← integral_sub_left_eq_self (fun x => E |t - a * x / a| * G (a * x)) volume t]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (e x).symm)
  have h2 : ∫ x in Iic (0 : ℝ), φ x = ∫ s in Ioi (0 : ℝ), E s * G (a * (t + s)) := by
    have h3 := integral_comp_neg_Ioi (0 : ℝ) φ
    rw [neg_zero] at h3
    rw [← h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [hφ, abs_neg, abs_of_pos (mem_Ioi.1 hs), sub_neg_eq_add]
  have h4 : ∫ x in Ioi (0 : ℝ), φ x = ∫ s in Ioi (0 : ℝ), E s * G (a * (t - s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [hφ, abs_of_pos (mem_Ioi.1 hs)]
  have h5 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hφi.integrableOn hφi.integrableOn
  rw [h2, h4, h1] at h5
  rw [add_comm, h5, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

/-- **Lemma 21.2**. -/
theorem proof : QD.PHomog.Stmt → QD.M16Inversion.Stmt := by
  intro _ D hD f hf hc r η hr hη u m w₁ w₂ h1 c1 h2 c2 T δ t hδ L s R
  set B : ℝ × ℝ → ℂ := fun p => star (w₂ p.2) ⬝ᵥ (T *ᵥ w₁ p.1) with hBdef
  have h1c := h1.continuous
  have h2c := h2.continuous
  have hBc : Continuous B := by
    simp only [hBdef, dotProduct, Matrix.mulVec, Pi.star_apply]
    fun_prop
  have hBs : HasCompactSupport B := by
    refine HasCompactSupport.of_support_subset_isCompact (c1.isCompact.prod c2.isCompact) fun p hp => ?_
    refine ⟨subset_tsupport w₁ fun h => hp ?_, subset_tsupport w₂ fun h => hp ?_⟩
    · simp [hBdef, h]
    · simp [hBdef, h]
  have hB : Integrable B := hBc.integrable_of_hasCompactSupport hBs
  set a : ℝ := r ^ 2 * δ with hadef
  have ha : 0 < a := by positivity
  set E : ℝ → ℂ := weight D f u r η with hEdef
  set G : ℝ → ℂ := pairT B with hGdef
  have hG : ∀ ϖ, G ϖ = star (fourierR w₂ ϖ) ⬝ᵥ (T *ᵥ fourierR w₁ ϖ) := fun ϖ =>
    integral_phase_pairing h1c c1 h2c c2 T ϖ
  have hP := integrable_side hD hf hc u hr hη hB hBc δ t 1 (fun p => psiPlus D f r η δ p.1 p.2 u) fun p => by
    rw [psiPlus, one_mul]
  have hM := integrable_side hD hf hc u hr hη hB hBc δ t (-1) (fun p => psiMinus D f r η δ p.1 p.2 u) fun p => by
    rw [psiMinus, neg_one_mul, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  have hL : ∀ p, L p = cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * B p * psiPlus D f r η δ p.1 p.2 u +
      cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * B p * psiMinus D f r η δ p.1 p.2 u := fun p =>
    mul_add _ _ _
  have hR : ∀ ϖ, R ϖ = E |t - ϖ / a| * G ϖ := by
    intro ϖ
    change ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / a|)) * heatFlow D f |t - ϖ / a| u : ℝ) : ℂ) *
      (star (fourierR w₂ ϖ) ⬝ᵥ (T *ᵥ fourierR w₁ ϖ)) = _
    rw [hG, Complex.ofReal_mul, ← heat_eq hD hf hc u (abs_nonneg _), hEdef, weight, neg_mul]
  have hEG : Integrable fun ϖ => E |t - ϖ / a| * G ϖ := by
    have hEc := continuous_weight hD hf hc u r η
    have hGc := continuous_pairT hB hBc
    have hexp : Integrable fun ϖ : ℝ => Real.exp (-(2 * r ^ 2 * η) * |t - ϖ / a|) :=
      ((integrable_exp_neg_abs (c := 2 * r ^ 2 * η) (by positivity)).comp_sub_left t).comp_div ha.ne'
    refine ((hexp.mul_const (heatBound f)).mul_const (∫ p, ‖B p‖)).mono' ?_ (Filter.Eventually.of_forall fun ϖ => ?_)
    · exact Continuous.aestronglyMeasurable (by simp only [hEdef, hGdef]; fun_prop)
    · have h0 := norm_weight_le hD hf hc u r η |t - ϖ / a|
      rw [norm_mul]
      exact mul_le_mul h0 (norm_pairT_le B ϖ) (norm_nonneg _) ((norm_nonneg _).trans h0)
  refine ⟨(hP.1.add hM.1).congr (Filter.Eventually.of_forall fun p => (hL p).symm),
    hEG.congr (Filter.Eventually.of_forall fun ϖ => (hR ϖ).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hL), integral_add hP.1 hM.1, hP.2, hM.2,
    integral_congr_ae (Filter.Eventually.of_forall hR), integral_two_sides ha hEG]
  simp only [one_mul, neg_one_mul, sub_neg_eq_add, ← hEdef, ← hGdef, ← hadef]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hadef]
  push_cast
  field_simp
  ring

end QD.M16Inversion
