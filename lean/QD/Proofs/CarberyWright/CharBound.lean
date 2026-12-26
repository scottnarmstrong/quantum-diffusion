module

public import QD.Proofs.CarberyWright.OneDim
public import QD.Defs.M5.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The tilted characteristic function of a diagonal Gaussian quadratic form

For `Z(y) = ∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)` under independent standard Gaussians and `r² = ∑ᵢ (2dᵢ² + βᵢ²)`:
`‖𝔼 exp((it - μ) Z)‖ ≤ 6 exp(2μ²r²) (1 + t²r²)^{-1/4}` whenever `|2μdᵢ| ≤ 1/10`. The bound is dimension-free.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Real

namespace QD.CarberyWright

variable {κ : Type*} [Fintype κ]

/-- The centred diagonal quadratic form `∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)`. -/
noncomputable def quadZ (d β : κ → ℝ) (y : κ → ℝ) : ℝ := ∑ i, (d i * (y i ^ 2 - 1) + β i * y i)

/-- Its variance `∑ᵢ (2dᵢ² + βᵢ²)`. -/
noncomputable def rsq (d β : κ → ℝ) : ℝ := ∑ i, (2 * d i ^ 2 + β i ^ 2)

example : quadZ (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 1) (fun _ => 2) = 2 := by simp [quadZ]

lemma rsq_nonneg (d β : κ → ℝ) : 0 ≤ rsq d β := Finset.sum_nonneg fun _ _ => by positivity

lemma measurable_quadZ (d β : κ → ℝ) : Measurable (quadZ d β) := by
  unfold quadZ
  fun_prop

lemma cexp_quadZ (z : ℂ) (d β : κ → ℝ) (y : κ → ℝ) :
    cexp (z * quadZ d β y) = ∏ i, cexp (z * (d i * ((y i : ℂ) ^ 2 - 1) + β i * y i)) := by
  rw [← Complex.exp_sum, quadZ]
  push_cast
  rw [Finset.mul_sum]

theorem integrable_cexp_quadZ (z : ℂ) (d β : κ → ℝ) (hz : ∀ i, (z * d i).re < 1 / 2) :
    Integrable (fun y => cexp (z * quadZ d β y)) (stdGaussianVec κ) := by
  simp_rw [cexp_quadZ]
  exact Integrable.fintype_prod (f := fun i (v : ℝ) => cexp (z * (d i * ((v : ℂ) ^ 2 - 1) + β i * v)))
    fun i => integrable_cexp_quad z (d i) (β i) (hz i)

theorem integral_cexp_quadZ (z : ℂ) (d β : κ → ℝ) :
    ∫ y, cexp (z * quadZ d β y) ∂stdGaussianVec κ =
      ∏ i, ∫ v, cexp (z * (d i * ((v : ℂ) ^ 2 - 1) + β i * v)) ∂gaussianReal 0 1 := by
  simp_rw [cexp_quadZ]
  exact integral_fintype_prod_eq_prod (fun i (v : ℝ) => cexp (z * (d i * ((v : ℂ) ^ 2 - 1) + β i * v)))

omit [Fintype κ] in
lemma one_add_sum_le_prod {s : Finset κ} {x : κ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
    nlinarith [hx j]

/-- The scalar inequality behind the decay: `(1 + 2U)^{-1/4} e^{-V/(3(1+4U))} ≤ 6 (1 + 2U + V)^{-1/4}`. -/
lemma scalar_decay {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (1 + 2 * U) ^ (-(1 / 4) : ℝ) * Real.exp (-(V / (3 * (1 + 4 * U)))) ≤ 6 * (1 + 2 * U + V) ^ (-(1 / 4) : ℝ) := by
  set P := 1 + 2 * U with hP
  have hP0 : 0 < P := by positivity
  set G := (1 + 2 * U + V) / P with hG
  have hG1 : 1 ≤ G := by rw [hG, le_div_iff₀ hP0]; linarith
  have hQ : 1 + 2 * U + V = P * G := by rw [hG]; field_simp
  rw [hQ, Real.mul_rpow hP0.le (by linarith)]
  have hX : G ≤ 6 * Real.exp (V / (3 * (1 + 4 * U))) := by
    have h1 := Real.add_one_le_exp (V / (3 * (1 + 4 * U)))
    have h2 : V / (6 * P) ≤ V / (3 * (1 + 4 * U)) := by
      apply div_le_div_of_nonneg_left hV (by positivity)
      rw [hP]; linarith
    have h3 : G = 1 + V / P := by rw [hG]; field_simp; linarith [hP]
    have h4 : V / (6 * P) = (V / P) / 6 := by field_simp
    have h5 : 0 ≤ V / P := by positivity
    nlinarith
  have hGr : G ^ (-1 : ℝ) ≤ G ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
  rw [Real.rpow_neg_one] at hGr
  have hE : Real.exp (-(V / (3 * (1 + 4 * U)))) ≤ 6 * G⁻¹ := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have : 6 * G⁻¹ * Real.exp (V / (3 * (1 + 4 * U))) = (6 * Real.exp (V / (3 * (1 + 4 * U)))) / G := by
      field_simp
    rw [this, le_div_iff₀ (by linarith), one_mul]
    exact hX
  have hp : 0 ≤ P ^ (-(1 / 4) : ℝ) := by positivity
  calc P ^ (-(1 / 4) : ℝ) * Real.exp (-(V / (3 * (1 + 4 * U))))
      ≤ P ^ (-(1 / 4) : ℝ) * (6 * G⁻¹) := by gcongr
    _ ≤ P ^ (-(1 / 4) : ℝ) * (6 * G ^ (-(1 / 4) : ℝ)) := by gcongr
    _ = _ := by ring

/-- **The tilted characteristic function bound**, dimension-free:
`‖𝔼 exp((it - μ) Z)‖ ≤ 6 exp(2μ²r²) (1 + t²r²)^{-1/4}` when `|2μdᵢ| ≤ 1/10` for all `i`. -/
theorem norm_integral_cexp_quadZ_le (μ t : ℝ) (d β : κ → ℝ) (h : ∀ i, |2 * μ * d i| ≤ 1 / 10) :
    ‖∫ y, cexp ((t * I - μ) * quadZ d β y) ∂stdGaussianVec κ‖ ≤
      6 * Real.exp (2 * μ ^ 2 * rsq d β) * (1 + t ^ 2 * rsq d β) ^ (-(1 / 4) : ℝ) := by
  set U := t ^ 2 * ∑ i, d i ^ 2 with hU
  set V := t ^ 2 * ∑ i, β i ^ 2 with hV
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by positivity
  rw [integral_cexp_quadZ, norm_prod]
  have hA : ∑ i, (4 * μ ^ 2 * d i ^ 2 + μ ^ 2 * β i ^ 2) ≤ 2 * μ ^ 2 * rsq d β := by
    rw [rsq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (μ * β i)]
  have hB : ∏ i, (1 + 2 * t ^ 2 * d i ^ 2) ^ (-(1 / 4) : ℝ) ≤ (1 + 2 * U) ^ (-(1 / 4) : ℝ) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have := one_add_sum_le_prod (s := Finset.univ) (x := fun i => 2 * t ^ 2 * d i ^ 2) (fun i => by positivity)
    calc 1 + 2 * U = 1 + ∑ i, 2 * t ^ 2 * d i ^ 2 := by
          rw [hU, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := this
  have hC : ∑ i, -(β i ^ 2 * t ^ 2) / (3 * (1 + 4 * t ^ 2 * d i ^ 2)) ≤ -(V / (3 * (1 + 4 * U))) := by
    have e : V / (3 * (1 + 4 * U)) = ∑ i, β i ^ 2 * t ^ 2 / (3 * (1 + 4 * U)) := by
      rw [← Finset.sum_div, hV, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : t ^ 2 * d i ^ 2 ≤ U := by
      rw [hU]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)) (by positivity)
    nlinarith
  have hD : 2 * U + V = t ^ 2 * rsq d β := by
    rw [hU, hV, rsq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc ∏ i, ‖∫ v, cexp ((t * I - μ) * (d i * ((v : ℂ) ^ 2 - 1) + β i * v)) ∂gaussianReal 0 1‖
      ≤ ∏ i, (Real.exp (4 * μ ^ 2 * d i ^ 2 + μ ^ 2 * β i ^ 2) * ((1 + 2 * t ^ 2 * d i ^ 2) ^ (-(1 / 4) : ℝ) *
          Real.exp (-(β i ^ 2 * t ^ 2) / (3 * (1 + 4 * t ^ 2 * d i ^ 2))))) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_integral_cexp_quad_le μ t (d i) (β i) (h i)
    _ = Real.exp (∑ i, (4 * μ ^ 2 * d i ^ 2 + μ ^ 2 * β i ^ 2)) * ((∏ i, (1 + 2 * t ^ 2 * d i ^ 2) ^ (-(1 / 4) : ℝ)) *
          Real.exp (∑ i, -(β i ^ 2 * t ^ 2) / (3 * (1 + 4 * t ^ 2 * d i ^ 2)))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Real.exp_sum, Real.exp_sum]
    _ ≤ Real.exp (2 * μ ^ 2 * rsq d β) * ((1 + 2 * U) ^ (-(1 / 4) : ℝ) * Real.exp (-(V / (3 * (1 + 4 * U))))) := by
        gcongr
    _ ≤ Real.exp (2 * μ ^ 2 * rsq d β) * (6 * (1 + 2 * U + V) ^ (-(1 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_left (scalar_decay hU0 hV0) (Real.exp_pos _).le
    _ = _ := by
        rw [add_assoc, hD]
        ring

lemma norm_cexp_ofReal_mul (θ x : ℝ) : ‖cexp ((θ : ℂ) * (x : ℂ))‖ = Real.exp (θ * x) := by
  rw [Complex.norm_exp, ← ofReal_mul, ofReal_re]

theorem integrable_rexp_quadZ (θ : ℝ) (d β : κ → ℝ) (h : ∀ i, |2 * θ * d i| ≤ 1 / 10) :
    Integrable (fun y => Real.exp (θ * quadZ d β y)) (stdGaussianVec κ) := by
  have hz : ∀ i, ((θ : ℂ) * d i).re < 1 / 2 := by
    intro i
    rw [← ofReal_mul, ofReal_re]
    have := (abs_le.1 (h i)).2
    linarith
  have := (integrable_cexp_quadZ (θ : ℂ) d β hz).norm
  simp_rw [norm_cexp_ofReal_mul] at this
  exact this

/-- The exponential moment bound `𝔼 e^{θZ} ≤ 6 e^{2θ²r²}` for `|2θdᵢ| ≤ 1/10`. -/
theorem integral_rexp_quadZ_le (θ : ℝ) (d β : κ → ℝ) (h : ∀ i, |2 * θ * d i| ≤ 1 / 10) :
    ∫ y, Real.exp (θ * quadZ d β y) ∂stdGaussianVec κ ≤ 6 * Real.exp (2 * θ ^ 2 * rsq d β) := by
  have h' : ∀ i, |2 * (-θ) * d i| ≤ 1 / 10 := fun i => by
    rw [show 2 * (-θ) * d i = -(2 * θ * d i) by ring, abs_neg]; exact h i
  have hb := norm_integral_cexp_quadZ_le (-θ) 0 d β h'
  have e1 : ∫ y, cexp (((0 : ℝ) * I - ((-θ : ℝ) : ℂ)) * quadZ d β y) ∂stdGaussianVec κ =
      ((∫ y, Real.exp (θ * quadZ d β y) ∂stdGaussianVec κ : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ofReal_zero, zero_mul, ofReal_neg, sub_neg_eq_add, zero_add]
    norm_cast
  rw [e1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun y => (Real.exp_pos _).le)] at hb
  simpa using hb

end QD.CarberyWright
