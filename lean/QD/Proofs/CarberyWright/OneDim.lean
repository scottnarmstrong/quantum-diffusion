module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Real

namespace QD.CarberyWright

/-- The exponential moment of a one-dimensional quadratic `d (y² - 1) + β y` of a standard Gaussian, for complex `z`
with `Re (z d) < 1/2` (completing the square). -/
theorem integral_cexp_quad (z : ℂ) (d β : ℝ) (hz : (z * d).re < 1 / 2) :
    ∫ y, cexp (z * (d * ((y : ℂ) ^ 2 - 1) + β * y)) ∂gaussianReal 0 1 =
      ((√(2 * π))⁻¹ : ℝ) * ((π / -(z * d - 1 / 2)) ^ (1 / 2 : ℂ) *
        cexp (-(z * d) - (z * β) ^ 2 / (4 * (z * d - 1 / 2)))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hre : (z * d - 1 / 2).re < 0 := by
    simp only [sub_re, one_div, inv_re, normSq_ofNat] at hz ⊢
    norm_num at hz ⊢
    linarith
  have h : ∀ y : ℝ, gaussianPDFReal 0 1 y • cexp (z * (d * ((y : ℂ) ^ 2 - 1) + β * y)) =
      ((√(2 * π))⁻¹ : ℝ) * cexp ((z * d - 1 / 2) * (y : ℂ) ^ 2 + (z * β) * y + (-(z * d))) := by
    intro y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul, ofReal_mul,
      ofReal_exp, ofReal_inv]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_cexp_quadratic hre]

/-- The modulus of the exponential moment of `integral_cexp_quad`. -/
theorem norm_integral_cexp_quad (z : ℂ) (d β : ℝ) (hz : (z * d).re < 1 / 2) :
    ‖∫ y, cexp (z * (d * ((y : ℂ) ^ 2 - 1) + β * y)) ∂gaussianReal 0 1‖ =
      (√‖1 - 2 * z * d‖)⁻¹ * Real.exp ((-(z * d) - (z * β) ^ 2 / (4 * (z * d - 1 / 2))).re) := by
  rw [integral_cexp_quad z d β hz, norm_mul, norm_mul, Complex.norm_exp]
  have hw : ‖-(z * d - 1 / 2)‖ = ‖1 - 2 * z * d‖ / 2 := by
    rw [norm_neg, show (1 : ℂ) - 2 * z * d = -2 * (z * d - 1 / 2) by ring, norm_mul]
    simp
  have hw0 : 0 < ‖1 - 2 * z * d‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, one_re, mul_re] at this hz
    norm_num at this hz
    nlinarith
  have hc : ‖((π : ℂ) / -(z * d - 1 / 2)) ^ (1 / 2 : ℂ)‖ = √((2 * π) / ‖1 - 2 * z * d‖) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, norm_div]
    push_cast
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_eq_rpow]
    congr 1
    field_simp
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Real.sqrt_div' _ hw0.le]
  have : 0 < √(2 * π) := by positivity
  field_simp

lemma exp_sub_two_sq_le (a : ℝ) (ha : |a| ≤ 1 / 10) : Real.exp (a - 2 * a ^ 2) ≤ 1 + a := by
  have h1 : |a - 2 * a ^ 2| ≤ 1 := by
    rw [abs_le] at ha ⊢
    constructor <;> nlinarith
  have h2 := Real.abs_exp_sub_one_sub_id_le h1
  rw [abs_le] at ha h2
  have h3 : (1 - 2 * a) ^ 2 ≤ 2 := by nlinarith
  have h4 : (a - 2 * a ^ 2) ^ 2 ≤ 2 * a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 h3)]
  nlinarith

/-- The modulus of a tilted characteristic function `𝔼 exp((it - μ)(d (y² - 1) + β y))`: Gaussian decay in `β t`,
power decay in `d t`, at the price of a factor `exp(O(μ² (d² + β²)))`. -/
theorem norm_integral_cexp_quad_le (μ t d β : ℝ) (h : |2 * μ * d| ≤ 1 / 10) :
    ‖∫ y, cexp ((t * I - μ) * (d * ((y : ℂ) ^ 2 - 1) + β * y)) ∂gaussianReal 0 1‖ ≤
      Real.exp (4 * μ ^ 2 * d ^ 2 + μ ^ 2 * β ^ 2) *
        ((1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) * Real.exp (-(β ^ 2 * t ^ 2) / (3 * (1 + 4 * t ^ 2 * d ^ 2)))) := by
  set a := 2 * μ * d with ha_def
  have ha1 : -(1 / 10) ≤ a := (abs_le.1 h).1
  have ha2 : a ≤ 1 / 10 := (abs_le.1 h).2
  have hz : ((t * I - μ) * d).re < 1 / 2 := by
    simp only [mul_re, sub_re, ofReal_re, I_re, ofReal_im, I_im, sub_im, mul_im]
    nlinarith
  rw [norm_integral_cexp_quad _ d β hz]
  set W := (1 + a) ^ 2 + (2 * t * d) ^ 2 with hW_def
  have hnorm : ‖1 - 2 * (t * I - μ) * d‖ ^ 2 = W := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, I_re, I_im, ofReal_re, ofReal_im, sub_im,
      one_im, mul_im]
    rw [hW_def, ha_def]
    ring
  have hW1 : (1 + a) ^ 2 * (1 + 2 * t ^ 2 * d ^ 2) ≤ W := by
    rw [hW_def]
    have : (1 + a) ^ 2 ≤ 2 := by nlinarith
    nlinarith [sq_nonneg (t * d)]
  have hWpos : 0 < W := by nlinarith
  have hre : (-((t * I - μ) * d) - ((t * I - μ) * β) ^ 2 / (4 * ((t * I - μ) * d - 1 / 2))).re =
      a / 2 + β ^ 2 * (μ ^ 2 * (1 + a) - t ^ 2 * (1 - a)) / (2 * W) := by
    have hden : (4 * ((t * I - μ) * (d : ℂ) - 1 / 2)) = ((-2 - 4 * μ * d : ℝ) : ℂ) + ((4 * t * d : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [hden]
    have hnum : ((t * I - μ) * (β : ℂ)) ^ 2 = (((μ ^ 2 - t ^ 2) * β ^ 2 : ℝ) : ℂ) + ((-2 * μ * t * β ^ 2 : ℝ) : ℂ) * I := by
      push_cast
      ring_nf
      rw [I_sq]
      ring
    rw [hnum, sub_re, neg_re, div_re]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im, normSq_apply, sub_re]
    rw [hW_def, ha_def]
    have h4 : (-2 - 4 * μ * d) * (-2 - 4 * μ * d) + 4 * t * d * (4 * t * d) = 4 * ((1 + 2 * μ * d) ^ 2 + (2 * t * d) ^ 2) := by
      ring
    simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]
    rw [h4]
    have : 0 < (1 + 2 * μ * d) ^ 2 + (2 * t * d) ^ 2 := by rw [← ha_def, ← hW_def]; exact hWpos
    field_simp
    ring
  rw [hre]
  -- the power factor
  have hq : (√‖1 - 2 * (t * I - μ) * d‖)⁻¹ ≤ Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) := by
    have hX : 0 < Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) := by positivity
    have hn0 : 0 < ‖1 - 2 * (t * I - μ) * d‖ := by
      by_contra hc
      have : ‖1 - 2 * (t * I - μ) * d‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
      rw [this] at hnorm
      linarith
    have hs : 0 < √‖1 - 2 * (t * I - μ) * d‖ := Real.sqrt_pos.2 hn0
    rw [inv_le_iff_one_le_mul₀ hs]
    have h4 : (Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) * √‖1 - 2 * (t * I - μ) * d‖) ^ 4 =
        Real.exp (4 * a ^ 2 - 2 * a) * (1 + 2 * t ^ 2 * d ^ 2)⁻¹ * W := by
      have e1 : ((1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ)) ^ 4 = (1 + 2 * t ^ 2 * d ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num [Real.rpow_neg_one]
      have e2 : (√‖1 - 2 * (t * I - μ) * d‖) ^ 4 = W := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (norm_nonneg _), hnorm]
      have e3 : Real.exp (a ^ 2 - a / 2) ^ 4 = Real.exp (4 * a ^ 2 - 2 * a) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, e1, e2, e3]
    have hexp : (1 + a) ^ 2 * Real.exp (4 * a ^ 2 - 2 * a) ≥ 1 := by
      have h1 := exp_sub_two_sq_le a h
      have h2 : Real.exp (2 * a - 4 * a ^ 2) ≤ (1 + a) ^ 2 := by
        rw [show 2 * a - 4 * a ^ 2 = (a - 2 * a ^ 2) + (a - 2 * a ^ 2) by ring, Real.exp_add,
          show (1 + a) ^ 2 = (1 + a) * (1 + a) by ring]
        exact mul_le_mul h1 h1 (Real.exp_pos _).le (by linarith)
      have h3 : Real.exp (4 * a ^ 2 - 2 * a) * Real.exp (2 * a - 4 * a ^ 2) = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [Real.exp_pos (4 * a ^ 2 - 2 * a), Real.exp_pos (2 * a - 4 * a ^ 2)]
    have hfin : 1 ≤ Real.exp (4 * a ^ 2 - 2 * a) * (1 + 2 * t ^ 2 * d ^ 2)⁻¹ * W := by
      have hp : 0 < 1 + 2 * t ^ 2 * d ^ 2 := by positivity
      have e : Real.exp (4 * a ^ 2 - 2 * a) * (1 + 2 * t ^ 2 * d ^ 2)⁻¹ * W =
          Real.exp (4 * a ^ 2 - 2 * a) * W / (1 + 2 * t ^ 2 * d ^ 2) := by field_simp
      rw [e, le_div_iff₀ hp, one_mul]
      have := mul_le_mul_of_nonneg_left hW1 (Real.exp_pos (4 * a ^ 2 - 2 * a)).le
      nlinarith
    have h0 : 0 ≤ Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) * √‖1 - 2 * (t * I - μ) * d‖ := by
      positivity
    by_contra hlt
    push Not at hlt
    have : (Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ) * √‖1 - 2 * (t * I - μ) * d‖) ^ 4 < 1 := by
      calc _ < (1 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt h0 (by norm_num)
        _ = 1 := one_pow _
    rw [h4] at this
    linarith
  -- the exponential factor
  have he : a / 2 + β ^ 2 * (μ ^ 2 * (1 + a) - t ^ 2 * (1 - a)) / (2 * W) ≤
      a / 2 + μ ^ 2 * β ^ 2 - β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2)) := by
    have hW2 : W ≤ 2 * (1 + 4 * t ^ 2 * d ^ 2) := by rw [hW_def]; nlinarith
    have hW3 : 81 / 100 ≤ W := by rw [hW_def]; nlinarith [sq_nonneg (2 * t * d)]
    have hA : β ^ 2 * μ ^ 2 * (1 + a) / (2 * W) ≤ μ ^ 2 * β ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ β ^ 2 * μ ^ 2 := by positivity
      nlinarith
    have hB : β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2)) ≤ β ^ 2 * t ^ 2 * (1 - a) / (2 * W) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ β ^ 2 * t ^ 2 := by positivity
      have hh : 2 * W ≤ 3 * (1 + 4 * t ^ 2 * d ^ 2) * (1 - a) := by rw [hW_def]; nlinarith [sq_nonneg (t * d)]
      nlinarith
    have : β ^ 2 * (μ ^ 2 * (1 + a) - t ^ 2 * (1 - a)) / (2 * W) =
        β ^ 2 * μ ^ 2 * (1 + a) / (2 * W) - β ^ 2 * t ^ 2 * (1 - a) / (2 * W) := by ring
    rw [this]
    linarith
  calc (√‖1 - 2 * (t * I - μ) * d‖)⁻¹ * Real.exp (a / 2 + β ^ 2 * (μ ^ 2 * (1 + a) - t ^ 2 * (1 - a)) / (2 * W))
      ≤ (Real.exp (a ^ 2 - a / 2) * (1 + 2 * t ^ 2 * d ^ 2) ^ (-(1 / 4) : ℝ)) *
          Real.exp (a / 2 + μ ^ 2 * β ^ 2 - β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2))) := by
        gcongr
    _ = _ := by
        rw [show -(β ^ 2 * t ^ 2) / (3 * (1 + 4 * t ^ 2 * d ^ 2)) = -(β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2))) by ring]
        have : 4 * μ ^ 2 * d ^ 2 = a ^ 2 := by rw [ha_def]; ring
        rw [this]
        have e : ∀ x y z : ℝ, Real.exp x * y * Real.exp z = Real.exp (x + z) * y := by
          intro x y z; rw [Real.exp_add]; ring
        rw [e, show a ^ 2 - a / 2 + (a / 2 + μ ^ 2 * β ^ 2 - β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2))) =
          (a ^ 2 + μ ^ 2 * β ^ 2) + -(β ^ 2 * t ^ 2 / (3 * (1 + 4 * t ^ 2 * d ^ 2))) by ring, Real.exp_add]
        ring

/-- The exponential of a one-dimensional quadratic is integrable when `Re (z d) < 1/2`: its integral has positive
modulus. -/
theorem integrable_cexp_quad (z : ℂ) (d β : ℝ) (hz : (z * d).re < 1 / 2) :
    Integrable (fun y : ℝ => cexp (z * (d * ((y : ℂ) ^ 2 - 1) + β * y))) (gaussianReal 0 1) := by
  by_contra H
  have h := norm_integral_cexp_quad z d β hz
  rw [integral_undef H, norm_zero] at h
  have hw0 : 0 < ‖1 - 2 * z * d‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, one_re, mul_re] at this hz
    norm_num at this hz
    nlinarith
  have : 0 < (√‖1 - 2 * z * d‖)⁻¹ * Real.exp ((-(z * d) - (z * β) ^ 2 / (4 * (z * d - 1 / 2))).re) := by
    have := Real.sqrt_pos.2 hw0
    positivity
  linarith

end QD.CarberyWright
