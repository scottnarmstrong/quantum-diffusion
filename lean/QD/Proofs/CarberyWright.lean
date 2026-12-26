module

public import QD.Statements.Background.CarberyWright
public import QD.Proofs.CarberyWright.Quadratic
public import QD.Proofs.CarberyWright.Core
public import QD.Proofs.CarberyWright.Arith
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Proof of the Carbery–Wright inequality for polynomials of degree at most two in standard Gaussians

The elementary degree-two route, with the passage to the `L²` norm done by an exponential tilt so that
the exponent `1/2` survives:

1. `QD.CarberyWright.exists_diagonal_form`: after a rotation (which preserves the Gaussian law), `p = m + Z` with
   `Z = ∑ᵢ (dᵢ (yᵢ² - 1) + βᵢ yᵢ)`; put `r² = ∑ᵢ (2dᵢ² + βᵢ²)`.
2. `QD.CarberyWright.norm_integral_cexp_quadZ_le`: `‖𝔼 e^{(it - μ)Z}‖ ≤ 6 e^{2μ²r²} (1 + t²r²)^{-1/4}` (dimension-free).
3. `QD.CarberyWright.measureReal_small_ball_le`: Gaussian smoothing with the tilt `μ = ±1/(20r)` towards the mean gives
   `P(|m + Z| ≤ δ) ≤ C₀ r^{-1/2} δ^{1/2} e^{(δ - |m|)/(20r)}`.
4. `QD.CarberyWright.lintegral_sq_le`: `‖p‖_{L²} ≤ 2|m| + 140r`; with `δ = ε(2|m| + 140r)` the factor
   `e^{-|m|/(20r)}` absorbs `(|m|/r)^{1/2}` (`QD.CarberyWright.closing_arith`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real MvPolynomial

namespace QD.CarberyWright

theorem proof : QD.CarberyWright.Stmt := by
  refine ⟨200 * smallBallConst + 10, ?_⟩
  intro κ _ p hp hp0 ε hε
  have hP : IsProbabilityMeasure (stdGaussianVec κ) := by unfold stdGaussianVec; infer_instance
  have hC0 : 0 ≤ smallBallConst := by
    have hK : 0 ≤ gaussHalfMoment := setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : 0 < u := hu
      positivity
    unfold smallBallConst
    positivity
  obtain ⟨T, m, d, β, hT, hsurj, hTp⟩ := exists_diagonal_form p hp
  have hf : ∀ y, eval (T y) p = m + quadZ d β y := hTp
  set N := (∫⁻ y, ‖eval y p‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ) ^ (1 / 2 : ℝ) with hN_def
  have hcont : Continuous fun x : κ → ℝ => eval x p := MvPolynomial.continuous_eval p
  have hmeas : Measurable fun x : κ → ℝ => eval x p := hcont.measurable
  have hN : N = (∫⁻ y, ‖m + quadZ d β y‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ) ^ (1 / 2 : ℝ) := by
    rw [hN_def, ← hT.lintegral_comp (f := fun x => ‖eval x p‖ₑ ^ (2 : ℝ)) (by fun_prop)]
    simp_rw [hf]
  have hSmeas : MeasurableSet {x : κ → ℝ | ‖eval x p‖ₑ ≤ ENNReal.ofReal ε * N} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← hT.measure_preimage hSmeas.nullMeasurableSet]
  have hpre : T ⁻¹' {x : κ → ℝ | ‖eval x p‖ₑ ≤ ENNReal.ofReal ε * N} =
      {y | ‖m + quadZ d β y‖ₑ ≤ ENNReal.ofReal ε * N} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf]
  rw [hpre]
  -- large `ε`: the bound exceeds one
  by_cases hε1 : 1 / 100 ≤ ε
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (1 / 10 : ℝ) ≤ ε ^ (1 / 2 : ℝ) := by
      calc (1 / 10 : ℝ) = (1 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (1 / 100 : ℝ) = (1 / 10) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hε1 (by norm_num)
    nlinarith
  push Not at hε1
  rcases (rsq_nonneg d β).eq_or_lt with hr | hr
  · -- degenerate case: `p ∘ T` is the constant `m`
    have hzero : ∀ i, 2 * d i ^ 2 + β i ^ 2 = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hr.symm i (Finset.mem_univ i)
    have hd : ∀ i, d i = 0 := fun i => by nlinarith [hzero i, sq_nonneg (d i), sq_nonneg (β i)]
    have hb : ∀ i, β i = 0 := fun i => by nlinarith [hzero i, sq_nonneg (d i), sq_nonneg (β i)]
    have hq : ∀ y, quadZ d β y = 0 := fun y => by simp [quadZ, hd, hb]
    have hm : m ≠ 0 := by
      intro hm
      apply hp0
      apply MvPolynomial.funext
      intro x
      obtain ⟨y, rfl⟩ := hsurj x
      rw [hf, hq, hm, map_zero]
      simp
    have hNm : N = ‖m‖ₑ := by
      rw [hN]
      simp_rw [hq, add_zero]
      rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul]
      norm_num
    have hempty : {y : κ → ℝ | ‖m + quadZ d β y‖ₑ ≤ ENNReal.ofReal ε * N} = ∅ := by
      ext y
      simp only [hq, add_zero, hNm, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : ‖m‖ₑ ≠ 0 := by simpa using hm
      have ht : ‖m‖ₑ ≠ ⊤ := enorm_ne_top
      calc ENNReal.ofReal ε * ‖m‖ₑ < 1 * ‖m‖ₑ := by
            apply ENNReal.mul_lt_mul_left h0 ht
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
        _ = ‖m‖ₑ := one_mul _
    rw [hempty, measure_empty]
    exact zero_le
  · -- the main case
    set r := √(rsq d β) with hr_def
    have hr0 : 0 < r := Real.sqrt_pos.2 hr
    set X := 2 * |m| + 140 * r with hX
    have hX0 : 0 < X := by positivity
    have hNX : N ≤ ENNReal.ofReal X := by
      rw [hN]
      calc (∫⁻ y, ‖m + quadZ d β y‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (X ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (lintegral_sq_le m d β hr) (by norm_num)
        _ = ENNReal.ofReal X := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              show X ^ 2 = X ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hX0.le]
            norm_num
    have hsub : {y : κ → ℝ | ‖m + quadZ d β y‖ₑ ≤ ENNReal.ofReal ε * N} ⊆
        {y | |m + quadZ d β y| ≤ ε * X} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have := hy.trans (mul_le_mul_right hNX _)
      rw [← ENNReal.ofReal_mul hε.le, Real.enorm_eq_ofReal_abs] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    have hδ : 0 < ε * X := by positivity
    have hsb := measureReal_small_ball_le m d β hr hδ
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine hsb.trans ?_
    have hR : rsq d β = r ^ 2 := (Real.sq_sqrt (rsq_nonneg d β)).symm
    rw [hR, Real.sqrt_sq hr0.le]
    exact closing_arith hC0 hr0 (abs_nonneg m) hε hε1

end QD.CarberyWright
