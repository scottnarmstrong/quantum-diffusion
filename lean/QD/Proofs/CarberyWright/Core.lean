module

public import QD.Proofs.CarberyWright.CharBound
public import QD.Proofs.CarberyWright.Smoothing

/-!
# Small-ball and second-moment bounds for `m + ∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)` under the standard Gaussian

With `r = √(∑ᵢ (2dᵢ² + βᵢ²))`, tilting by `μ = ±1/(20r)` towards the mean gives
`P(|m + Z| ≤ δ) ≤ C₀ √(δ/r) e^{(δ - |m|)/(20r)}`, and `𝔼 (m + Z)² ≤ (2|m| + 140 r)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Real Set

namespace QD.CarberyWright

variable {κ : Type*} [Fintype κ]

/-- The constant of the small-ball bound. -/
noncomputable def smallBallConst : ℝ := 12 * gaussHalfMoment * Real.exp (1 / 2 + 1 / 200) / √(2 * π)

example : smallBallConst = 12 * gaussHalfMoment * Real.exp (1 / 2 + 1 / 200) / √(2 * π) := rfl

lemma abs_two_mul_le_of_rsq {d β : κ → ℝ} (hr : 0 < rsq d β) {μ : ℝ}
    (hμ : |μ| = 1 / (20 * √(rsq d β))) (i : κ) : |2 * μ * d i| ≤ 1 / 10 := by
  have hs : 0 < √(rsq d β) := Real.sqrt_pos.2 hr
  have hdi : |d i| ≤ √(rsq d β) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : d i ^ 2 ≤ 2 * d i ^ 2 + β i ^ 2 := by nlinarith [sq_nonneg (β i), sq_nonneg (d i)]
    exact this.trans (Finset.single_le_sum (f := fun j => 2 * d j ^ 2 + β j ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  rw [abs_mul, abs_mul, hμ, abs_two]
  calc 2 * (1 / (20 * √(rsq d β))) * |d i| ≤ 2 * (1 / (20 * √(rsq d β))) * √(rsq d β) := by gcongr
    _ = 1 / 10 := by field_simp; norm_num

/-- **Small-ball bound** for a non-degenerate diagonal quadratic. -/
theorem measureReal_small_ball_le (m : ℝ) (d β : κ → ℝ) (hr : 0 < rsq d β) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianVec κ).real {y | |m + quadZ d β y| ≤ δ} ≤
      smallBallConst * (rsq d β ^ (-(1 / 4) : ℝ) * δ ^ (1 / 2 : ℝ)) *
        Real.exp ((δ - |m|) / (20 * √(rsq d β))) := by
  have hP : IsProbabilityMeasure (stdGaussianVec κ) := by unfold stdGaussianVec; infer_instance
  set R := rsq d β with hR
  set r := √R with hr_def
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  set σ : ℝ := if 0 ≤ m then 1 else -1 with hσ
  have hσm : σ * m = |m| := by
    rw [hσ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  set μ := σ / (20 * r) with hμ
  have hμa : |μ| = 1 / (20 * r) := by
    rw [hμ, abs_div, hσa, abs_of_pos (by positivity)]
  have hcond : ∀ i, |2 * μ * d i| ≤ 1 / 10 := abs_two_mul_le_of_rsq hr hμa
  have hcond' : ∀ i, |2 * (-μ) * d i| ≤ 1 / 10 := fun i => by
    rw [show 2 * (-μ) * d i = -(2 * μ * d i) by ring, abs_neg]; exact hcond i
  have hint : Integrable (fun y => Real.exp (-μ * (m + quadZ d β y))) (stdGaussianVec κ) := by
    have := (integrable_rexp_quadZ (-μ) d β hcond').const_mul (Real.exp (-μ * m))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hfm : Measurable fun y => m + quadZ d β y := (measurable_quadZ d β).const_add m
  have hsm := measureReal_abs_le_le (stdGaussianVec κ) hfm μ hδ hint
  -- the characteristic function of `m + Z`
  have hphi : ∀ t : ℝ, ‖∫ y, cexp ((t * I - μ) * ((m + quadZ d β y : ℝ) : ℂ)) ∂stdGaussianVec κ‖ ≤
      Real.exp (-μ * m) * (6 * Real.exp (2 * μ ^ 2 * R) * (1 + t ^ 2 * R) ^ (-(1 / 4) : ℝ)) := by
    intro t
    have e : ∀ y, cexp ((t * I - μ) * ((m + quadZ d β y : ℝ) : ℂ)) =
        cexp ((t * I - μ) * m) * cexp ((t * I - μ) * quadZ d β y) := by
      intro y; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_const_mul, norm_mul, Complex.norm_exp]
    have hre : ((t * I - μ) * (m : ℂ)).re = -μ * m := by simp [mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_left (norm_integral_cexp_quadZ_le μ t d β hcond) (Real.exp_pos _).le
  set A := Real.exp (-μ * m) * (6 * Real.exp (2 * μ ^ 2 * R))
  have hA0 : 0 ≤ A := by positivity
  have hti : ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) *
        ‖∫ y, cexp ((t * I - μ) * ((m + quadZ d β y : ℝ) : ℂ)) ∂stdGaussianVec κ‖ ≤
      A * (2 * gaussHalfMoment * R ^ (-(1 / 4) : ℝ) * δ ^ (-(1 / 2) : ℝ)) := by
    have h1 := integral_gauss_decay_le hδ hr
    have h2 := integrable_gauss_decay hδ hr.le
    calc _ ≤ ∫ t : ℝ, A * (Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * R) ^ (-(1 / 4) : ℝ)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) (h2.const_mul A)
            (ae_of_all _ fun t => ?_)
          calc Real.exp (-(δ ^ 2 / 2) * t ^ 2) *
                ‖∫ y, cexp ((t * I - μ) * ((m + quadZ d β y : ℝ) : ℂ)) ∂stdGaussianVec κ‖
              ≤ Real.exp (-(δ ^ 2 / 2) * t ^ 2) *
                  (Real.exp (-μ * m) * (6 * Real.exp (2 * μ ^ 2 * R) * (1 + t ^ 2 * R) ^ (-(1 / 4) : ℝ))) := by
                gcongr
                exact hphi t
            _ = _ := by simp only [A]; ring
      _ = A * ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * R) ^ (-(1 / 4) : ℝ) := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hK : 0 ≤ gaussHalfMoment := setIntegral_nonneg measurableSet_Ioi fun u hu => by
    have : 0 < u := hu
    positivity
  calc (stdGaussianVec κ).real {y | |m + quadZ d β y| ≤ δ}
      ≤ Real.exp (1 / 2 + |μ| * δ) * (δ / √(2 * π)) *
          (A * (2 * gaussHalfMoment * R ^ (-(1 / 4) : ℝ) * δ ^ (-(1 / 2) : ℝ))) := by
        refine hsm.trans ?_
        gcongr
    _ = _ := by
        have hμm : -μ * m = -(|m| / (20 * r)) := by
          rw [← hσm, hμ]; field_simp
        have hμ2 : 2 * μ ^ 2 * R = 1 / 200 := by
          have : μ ^ 2 = 1 / (400 * R) := by
            rw [← sq_abs, hμa, div_pow, mul_pow, hr_def, Real.sq_sqrt hr.le]
            norm_num
          rw [this]; field_simp; norm_num
        have hδh : δ * δ ^ (-(1 / 2) : ℝ) = δ ^ (1 / 2 : ℝ) := by
          have := Real.rpow_add hδ 1 (-(1 / 2))
          rw [Real.rpow_one] at this
          rw [← this]
          norm_num
        simp only [A, smallBallConst, hμa, hμm, hμ2]
        have e1 : Real.exp (1 / 2 + 1 / (20 * r) * δ) * Real.exp (-(|m| / (20 * r))) * Real.exp (1 / 200) =
            Real.exp (1 / 2 + 1 / 200) * Real.exp ((δ - |m|) / (20 * r)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          field_simp
          ring
        have e2 : ∀ X Y Z W : ℝ, X * (δ / √(2 * π)) * (Y * (6 * Z) * (2 * gaussHalfMoment * W * δ ^ (-(1 / 2) : ℝ))) =
            (X * Y * Z) * (12 * gaussHalfMoment / √(2 * π) * (W * (δ * δ ^ (-(1 / 2) : ℝ)))) := by
          intro X Y Z W; ring
        rw [← hδh, e2, e1]
        ring

lemma sq_le_two_exp_add (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  rcases le_total 0 x with hx | hx
  · have := Real.quadratic_le_exp_of_nonneg hx
    have := Real.exp_pos (-x)
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hx)
    have := Real.exp_pos x
    nlinarith

/-- **Second moment.** `𝔼 (m + Z)² ≤ (2|m| + 140 r)²` in lower-integral form. -/
theorem lintegral_sq_le (m : ℝ) (d β : κ → ℝ) (hr : 0 < rsq d β) :
    ∫⁻ y, ‖m + quadZ d β y‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ ≤
      ENNReal.ofReal ((2 * |m| + 140 * √(rsq d β)) ^ 2) := by
  have hP : IsProbabilityMeasure (stdGaussianVec κ) := by unfold stdGaussianVec; infer_instance
  set R := rsq d β with hR
  set r := √R with hr_def
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hrR : r ^ 2 = R := Real.sq_sqrt hr.le
  set θ := 1 / (20 * r) with hθ
  have hθa : |θ| = 1 / (20 * r) := abs_of_pos (by positivity)
  have hθa' : |-θ| = 1 / (20 * r) := by rw [abs_neg, hθa]
  have hc1 := abs_two_mul_le_of_rsq hr hθa
  have hc2 := abs_two_mul_le_of_rsq hr hθa'
  set G : (κ → ℝ) → ℝ := fun y => 2 * m ^ 2 + 1600 * R * (Real.exp (θ * quadZ d β y) + Real.exp (-θ * quadZ d β y))
    with hG
  have hGint : Integrable G (stdGaussianVec κ) :=
    (integrable_const _).add (((integrable_rexp_quadZ θ d β hc1).add
      (integrable_rexp_quadZ (-θ) d β hc2)).const_mul _)
  have hpt : ∀ y, (m + quadZ d β y) ^ 2 ≤ G y := by
    intro y
    have h1 := sq_le_two_exp_add (θ * quadZ d β y)
    have h2 : quadZ d β y ^ 2 = 400 * R * (θ * quadZ d β y) ^ 2 := by
      rw [hθ, mul_pow, div_pow, mul_pow, hrR]; field_simp; norm_num
    have h3 : (m + quadZ d β y) ^ 2 ≤ 2 * m ^ 2 + 2 * quadZ d β y ^ 2 := by
      nlinarith [sq_nonneg (m - quadZ d β y)]
    simp only [hG, neg_mul]
    rw [h2] at h3
    nlinarith
  calc ∫⁻ y, ‖m + quadZ d β y‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ
      ≤ ∫⁻ y, ENNReal.ofReal (G y) ∂stdGaussianVec κ := by
        refine lintegral_mono fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
        exact hpt y
    _ = ENNReal.ofReal (∫ y, G y ∂stdGaussianVec κ) :=
        (ofReal_integral_eq_lintegral_ofReal hGint (ae_of_all _ fun y => by simp only [hG]; positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e : ∫ y, G y ∂stdGaussianVec κ = 2 * m ^ 2 + 1600 * R * (∫ y, Real.exp (θ * quadZ d β y) ∂stdGaussianVec κ +
            ∫ y, Real.exp (-θ * quadZ d β y) ∂stdGaussianVec κ) := by
          simp only [hG]
          rw [integral_add (integrable_const _), integral_const, integral_const_mul,
            integral_add (integrable_rexp_quadZ θ d β hc1) (integrable_rexp_quadZ (-θ) d β hc2)]
          · simp
          · exact ((integrable_rexp_quadZ θ d β hc1).add (integrable_rexp_quadZ (-θ) d β hc2)).const_mul _
        rw [e]
        have b1 := integral_rexp_quadZ_le θ d β hc1
        have b2 := integral_rexp_quadZ_le (-θ) d β hc2
        have hθ2 : 2 * θ ^ 2 * R = 1 / 200 := by
          rw [hθ, div_pow, mul_pow, ← hrR]; field_simp; norm_num
        rw [neg_sq, hθ2] at b2
        rw [hθ2] at b1
        have hexp : Real.exp (1 / 200) ≤ 101 / 100 := by
          have := Real.exp_bound' (x := 1 / 200) (by norm_num) (by norm_num) (n := 2) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hR0 : 0 ≤ R := hr.le
        have hm : 0 ≤ |m| := abs_nonneg m
        have : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
        nlinarith [mul_nonneg hm hr0.le]

end QD.CarberyWright
