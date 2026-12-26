module

public import QD.Proofs.GaussianIsoperimetry.GaussianCDF
public import QD.Proofs.GaussianIsoperimetry.Poincare
public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian tails used for the isoperimetric inequality

* `gaussianCDF_sub_ge`: `Φ(b) - Φ(a) ≥ (b - a) m` when the density is at least `m` on `[a, b]`.
* `gaussianCDF_neg_one_le`: `Φ(-1) ≤ 1/4`.
* `one_sub_gaussianCDF_le`: `1 - Φ(t) ≤ e^{-t²/2}` for `t ≥ 0` (Chernoff).
* `eventually_gaussianCDF_le_ball`: for `δ ∈ (0,1)` and all large `ρ`, the Euclidean ball of radius `ρ` has
  standard Gaussian measure at least `Φ((1-δ)ρ)` (Chernoff for `|ξ|²` against `1 - Φ(t) ≥ φ(t+1)`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open QD.GaussianIsoperimetry.Gaussian (standardGaussianMeasure)

namespace QD.GaussianIsoperimetry

/-- The increment of `Φ` over `[a, b]` is at least `(b - a) m` when the density is at least `m` there. -/
theorem gaussianCDF_sub_ge {a b m : ℝ} (hab : a ≤ b)
    (hm : ∀ x ∈ Icc a b, m ≤ gaussianPDFReal 0 1 x) :
    (b - a) * m ≤ gaussianCDF b - gaussianCDF a := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (gaussianPDFReal 0 1) volume u v := fun u v =>
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have heq : gaussianCDF b - gaussianCDF a = ∫ z in a..b, gaussianPDFReal 0 1 z := by
    rw [gaussianCDF_eq_integral_add b, gaussianCDF_eq_integral_add a, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]
  rw [heq]
  calc (b - a) * m = ∫ _ in a..b, m := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ z in a..b, gaussianPDFReal 0 1 z :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) hm

/-- The standard Gaussian density at `x` is at least its value at `y` when `|x| ≤ |y|`. -/
theorem gaussianPDFReal_le_of_sq_le {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  gcongr

/-- `Φ(0) = 1/2`. -/
theorem gaussianCDF_zero : gaussianCDF 0 = 1 / 2 := by
  have hsymm : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x
    simp
  have hnull : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have hsplit : (gaussianReal 0 1).real (Ici 0) = (gaussianReal 0 1).real (Ioi 0) :=
    measureReal_congr (Ioi_ae_eq_Ici' hnull).symm
  have hcompl : (gaussianReal 0 1).real (Ioi 0) = 1 - (gaussianReal 0 1).real (Iic 0) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [gaussianCDF, cdf_eq_real]
  linarith

/-- `Φ(-1) ≤ 1/4`: the density is at least `φ(1)` on `[-1, -1/2]` and `φ(1/2)` on `[-1/2, 0]`. -/
theorem gaussianCDF_neg_one_le : gaussianCDF (-1) ≤ 1 / 4 := by
  have h1 := gaussianCDF_sub_ge (a := -1) (b := -1 / 2) (m := gaussianPDFReal 0 1 1) (by norm_num)
    fun x hx => gaussianPDFReal_le_of_sq_le (by nlinarith [hx.1, hx.2])
  have h2 := gaussianCDF_sub_ge (a := -1 / 2) (b := 0) (m := gaussianPDFReal 0 1 (1 / 2)) (by norm_num)
    fun x hx => gaussianPDFReal_le_of_sq_le (by nlinarith [hx.1, hx.2])
  rw [gaussianCDF_zero] at h2
  rw [gaussianPDFReal_zero_one] at h1 h2
  have e1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ 2 / 2)
    norm_num at this ⊢
    linarith
  have e2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 : ℝ) ^ 2 / 2) := by
    have := Real.add_one_le_exp (-(1 : ℝ) ^ 2 / 2)
    norm_num at this ⊢
    linarith
  have hs : Real.sqrt (2 * Real.pi) ≤ 11 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hspos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hc : (4 / 11 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]
    linarith
  nlinarith [mul_le_mul hc e1 (by norm_num) (inv_nonneg.2 hspos.le),
    mul_le_mul hc e2 (by norm_num) (inv_nonneg.2 hspos.le)]

/-- Chernoff: `1 - Φ(t) ≤ e^{-t²/2}` for `t ≥ 0`. -/
theorem one_sub_gaussianCDF_le {t : ℝ} (ht : 0 ≤ t) :
    1 - gaussianCDF t ≤ Real.exp (-(t ^ 2 / 2)) := by
  have hch := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) t ht
    (integrable_exp_mul_gaussianReal t)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at hch
  have hsub : (gaussianReal 0 1).real (Iic t)ᶜ ≤ (gaussianReal 0 1).real {ω | t ≤ id ω} :=
    measureReal_mono fun ω hω => le_of_lt (not_le.1 hω)
  rw [probReal_compl_eq_one_sub measurableSet_Iic] at hsub
  rw [gaussianCDF, cdf_eq_real]
  refine hsub.trans (hch.trans_eq ?_)
  congr 1
  push_cast
  ring

/-- For `t ≥ 0`, `Φ(t) ≤ 1 - φ(t + 1)`. -/
theorem gaussianCDF_le_one_sub_pdf {t : ℝ} (ht : 0 ≤ t) :
    gaussianCDF t ≤ 1 - gaussianPDFReal 0 1 (t + 1) := by
  have h := gaussianCDF_sub_ge (a := t) (b := t + 1) (m := gaussianPDFReal 0 1 (t + 1)) (by linarith)
    fun x hx => gaussianPDFReal_le_of_sq_le (by nlinarith [hx.1, hx.2])
  have h1 := (gaussianCDF_lt_one (t + 1)).le
  linarith

/-- `exp (θ x² / 2)` is integrable under the standard Gaussian for `θ < 1`. -/
theorem integrable_exp_sq_gaussianReal {θ : ℝ} (hθ : θ < 1) :
    Integrable (fun x : ℝ => Real.exp (θ * x ^ 2 / 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hb : 0 < (1 - θ) / 2 := by linarith
  refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
    (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF, smul_eq_mul, gaussianPDFReal_zero_one]
  rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The Euclidean norm of `x : Fin n → ℝ`. -/
def euclNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem continuous_euclNorm (n : ℕ) : Continuous (euclNorm (n := n)) := by
  unfold euclNorm
  fun_prop

/-- Chernoff for `|ξ|²/2` at `θ < 1`: the Euclidean ball of radius `ρ ≥ 0` has Gaussian measure at least
`1 - exp(-θρ²/2) M^n`, `M = 𝔼 exp(θ ξ₁²/2)`. -/
theorem ball_ge_one_sub {n : ℕ} {θ ρ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hρ : 0 ≤ ρ) :
    1 - Real.exp (-θ * (ρ ^ 2 / 2)) *
        (∫ x, Real.exp (θ * x ^ 2 / 2) ∂gaussianReal 0 1) ^ n ≤
      (standardGaussianMeasure n).real {x | euclNorm x ≤ ρ} := by
  set X : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 2 / 2
  have hprod : (fun x => Real.exp (θ * X x)) = fun x => ∏ i, Real.exp (θ * x i ^ 2 / 2) := by
    funext x
    simp only [X, Finset.mul_sum, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hint : Integrable (fun x => Real.exp (θ * X x)) (standardGaussianMeasure n) := by
    rw [hprod]
    exact Integrable.fintype_prod fun _ => integrable_exp_sq_gaussianReal hθ
  have hch := measure_ge_le_exp_mul_mgf (ρ ^ 2 / 2) hθ0 hint
  have hmgf : mgf X (standardGaussianMeasure n) θ =
      (∫ x, Real.exp (θ * x ^ 2 / 2) ∂gaussianReal 0 1) ^ n := by
    rw [mgf, hprod, Gaussian.standardGaussianMeasure,
      integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (θ * x ^ 2 / 2)), Fintype.card_fin]
  rw [hmgf] at hch
  have hmeas : MeasurableSet {x : Fin n → ℝ | euclNorm x ≤ ρ} :=
    measurableSet_le (continuous_euclNorm n).measurable measurable_const
  have hsub : (standardGaussianMeasure n).real {x | euclNorm x ≤ ρ}ᶜ ≤
      (standardGaussianMeasure n).real {x | ρ ^ 2 / 2 ≤ X x} := by
    refine measureReal_mono fun x hx => ?_
    have hlt : ρ < euclNorm x := not_le.1 hx
    have hsq : ρ ^ 2 < ∑ i, x i ^ 2 := (Real.lt_sqrt hρ).1 hlt
    simp only [X, mem_ofPred_eq, ← Finset.sum_div]
    linarith
  rw [probReal_compl_eq_one_sub hmeas] at hsub
  linarith

/-- For `δ ∈ (0, 1)` and every large `ρ`, the Euclidean ball of radius `ρ` has standard Gaussian measure at
least `Φ((1-δ)ρ)`. -/
theorem eventually_gaussianCDF_le_ball (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ ρ in atTop, gaussianCDF ((1 - δ) * ρ) ≤ (standardGaussianMeasure n).real {x | euclNorm x ≤ ρ} := by
  set θ := 1 - δ
  set M := ∫ x, Real.exp (θ * x ^ 2 / 2) ∂gaussianReal 0 1
  have hM : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  have hMn : M ^ n ≤ Real.exp (n * M) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hM (by linarith [Real.add_one_le_exp M]) n
  have ha : 0 < δ * θ := mul_pos hδ0 (by simp only [θ]; linarith)
  have hn : 0 ≤ (n : ℝ) * M := mul_nonneg n.cast_nonneg hM
  refine eventually_atTop.2 ⟨max 1 (2 * (3 + n * M) / (δ * θ)), fun ρ hρ => ?_⟩
  have hρ1 : 1 ≤ ρ := le_of_max_le_left hρ
  have hρ2 : 2 * (3 + n * M) / (δ * θ) ≤ ρ := le_of_max_le_right hρ
  have hρ2' : 2 * (3 + n * M) ≤ ρ * (δ * θ) := (div_le_iff₀ ha).1 hρ2
  have hball := ball_ge_one_sub (n := n) (θ := θ) (ρ := ρ) (by simp only [θ]; linarith)
    (by simp only [θ]; linarith) (by linarith)
  have hθρ : 0 ≤ θ * ρ := mul_nonneg (by simp only [θ]; linarith) (by linarith)
  have hcdf := gaussianCDF_le_one_sub_pdf hθρ
  rw [gaussianPDFReal_zero_one] at hcdf
  -- `φ(θρ + 1) ≥ exp(-2 - (θρ+1)²/2)` because `1/√(2π) ≥ 1/3 ≥ e^{-2}`.
  have hs : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hspos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hc : Real.exp (-2) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hspos]
    linarith [Real.add_one_le_exp 2]
  have hφ : Real.exp (-2 + -(θ * ρ + 1) ^ 2 / 2) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ * ρ + 1) ^ 2 / 2) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have htail : Real.exp (-θ * (ρ ^ 2 / 2)) * M ^ n ≤ Real.exp (-2 + -(θ * ρ + 1) ^ 2 / 2) := by
    calc Real.exp (-θ * (ρ ^ 2 / 2)) * M ^ n
        ≤ Real.exp (-θ * (ρ ^ 2 / 2)) * Real.exp (n * M) :=
          mul_le_mul_of_nonneg_left hMn (Real.exp_pos _).le
      _ = Real.exp (-θ * (ρ ^ 2 / 2) + n * M) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-2 + -(θ * ρ + 1) ^ 2 / 2) := by
          rw [Real.exp_le_exp]
          have hθ' : θ = 1 - δ := rfl
          nlinarith [mul_le_mul_of_nonneg_left hρ2' (by linarith : (0 : ℝ) ≤ ρ)]
  linarith
