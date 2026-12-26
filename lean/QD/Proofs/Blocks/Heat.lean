module

public import QD.Lib.DMGood
public import QD.Defs.M17.Filters
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Proposition 21.1: the heat flow of a cut-off character

For `𝒟` with `GoodDM`, `τ ≥ 0` and a cutoff `ζ` (`0 ≤ ζ ≤ 1`, `ζ = 1` on the ball of
radius `1/2`), the real tests `ζ(y/ρ) cos(q·y)`, `ζ(y/ρ) sin(q·y)` have heat flows `h_c, h_s` at `u` (`|u| ≤ ρ/4`) with
`|h_c + i h_s - e^{iq·u - τ q·𝒟q}| ≤ 288 τ/ρ²`: the character integrates to the characteristic function of `N(0, 2τ𝒟)`
(Mathlib's `charFun_multivariateGaussian`), and the cutoff changes it on `{|y| > ρ/4}` only, whose probability is at most
`16 E|y|²/ρ² = 16 tr(2τ𝒟)/ρ²` (Chebyshev).
-/

@[expose] public section

open MeasureTheory Complex ProbabilityTheory QD.Lib.DMGood
open scoped Matrix RealInnerProductSpace

namespace QD.Blocks

/-- The cut-off cosine test `y ↦ ζ(y/ρ) cos(q·y)`. -/
noncomputable def cosTest (ζ : R3 → ℝ) (ρ : ℝ) (q : R3) (y : R3) : ℝ :=
  ζ (ρ⁻¹ • y) * Real.cos ⟪q, y⟫

/-- The cut-off sine test `y ↦ ζ(y/ρ) sin(q·y)`. -/
noncomputable def sinTest (ζ : R3 → ℝ) (ρ : ℝ) (q : R3) (y : R3) : ℝ :=
  ζ (ρ⁻¹ • y) * Real.sin ⟪q, y⟫

lemma posSemidef_of_goodDM {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((2 * τ) • D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, hD.1]
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (hD.2 x).1

lemma diag_le_of_goodDM {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) (i : Fin 3) : D i i ≤ 3 := by
  have h := (hD.2 (Pi.single i 1)).2
  simp only [Matrix.mulVec_single, dotProduct_single, mul_one] at h
  simpa [Matrix.col_apply] using h

/-- `E|y|² = tr S` for `y ~ N(0, S)`, `S ⪰ 0`. -/
lemma integral_norm_sq_gaussian {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) :
    ∫ y, ‖y‖ ^ 2 ∂(gaussianLaw 0 S) = ∑ i, S i i := by
  unfold gaussianLaw
  have hcoord : ∀ i : Fin 3, ∫ y : R3, (y i) ^ 2 ∂(multivariateGaussian 0 S) = S i i := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : R3)) hS (i := i)
    have hmean : ∫ y : R3, y i ∂(multivariateGaussian 0 S) = 0 := by
      have h := integral_map (μ := multivariateGaussian 0 S) hmp.measurable.aemeasurable
        (f := fun x : ℝ => x) aestronglyMeasurable_id
      rw [hmp.map_eq] at h
      rw [← h]
      simp
    rw [← variance_of_integral_eq_zero (by fun_prop) hmean, variance_eval_multivariateGaussian hS]
  have hint : ∀ i : Fin 3, Integrable (fun y : R3 => (y i) ^ 2) (multivariateGaussian 0 S) := by
    intro i
    have h2 : MemLp (fun y : R3 => y i) 2 (multivariateGaussian 0 S) :=
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).comp_memLp' IsGaussian.memLp_two_id
    exact h2.integrable_sq
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => hcoord i

/-- The characteristic function of the heat kernel at the character. -/
lemma integral_char_gaussian {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {τ : ℝ} (hτ : 0 ≤ τ) (q u : R3) :
    ∫ y, cexp (I * (⟪q, u - y⟫ : ℂ)) ∂(gaussianLaw 0 ((2 * τ) • D)) =
      cexp (I * (⟪q, u⟫ : ℂ) - ((τ * quadForm D q : ℝ) : ℂ)) := by
  have hS := posSemidef_of_goodDM hD hτ
  have h1 : (fun y : R3 => cexp (I * (⟪q, u - y⟫ : ℂ))) =
      fun y => cexp (I * (⟪q, u⟫ : ℂ)) * cexp ((⟪y, -q⟫ : ℝ) * I) := by
    ext y
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right, inner_neg_right, real_inner_comm y q]
    push_cast
    ring
  rw [h1, integral_const_mul]
  unfold gaussianLaw
  rw [← charFun_apply, charFun_multivariateGaussian hS, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, WithLp.ofLp_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, smul_eq_mul]
  push_cast
  ring

lemma integrable_bdd {N : Measure R3} [IsProbabilityMeasure N] {g : R3 → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, ‖g y‖ ≤ C) : Integrable g N :=
  (integrable_const C).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma integrable_bdd_real {N : Measure R3} [IsProbabilityMeasure N] {g : R3 → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : Integrable g N :=
  (integrable_const C).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hC y)

lemma abs_cut_le {ζ : R3 → ℝ} (hζ0 : ∀ y, 0 ≤ ζ y) (hζ1 : ∀ y, ζ y ≤ 1) (y : R3) : |ζ y| ≤ 1 := by
  rw [abs_of_nonneg (hζ0 y)]
  exact hζ1 y

/-- The heat flows of the cut-off cosine and sine tests combine to the heat flow of the cut-off character. -/
lemma heat_cut_combo (D : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) {ζ : R3 → ℝ}
    (hζc : Continuous ζ) (hζ0 : ∀ y, 0 ≤ ζ y) (hζ1 : ∀ y, ζ y ≤ 1) (ρ : ℝ) (q u : R3) :
    ((heatFlow D (cosTest ζ ρ q) τ u : ℝ) : ℂ) + I * ((heatFlow D (sinTest ζ ρ q) τ u : ℝ) : ℂ) =
      ∫ y, ((ζ (ρ⁻¹ • (u - y)) : ℝ) : ℂ) * cexp (I * (⟪q, u - y⟫ : ℂ)) ∂(gaussianLaw 0 ((2 * τ) • D)) := by
  have : IsProbabilityMeasure (gaussianLaw 0 ((2 * τ) • D)) := by unfold gaussianLaw; infer_instance
  have hcc : Continuous fun y : R3 => ζ (ρ⁻¹ • (u - y)) := hζc.comp (by fun_prop)
  have ha : Integrable (fun y : R3 => cosTest ζ ρ q (u - y)) (gaussianLaw 0 ((2 * τ) • D)) := by
    refine integrable_bdd_real (C := 1) (hcc.mul (by fun_prop)) fun y => ?_
    rw [cosTest, abs_mul]
    exact (mul_le_mul (abs_cut_le hζ0 hζ1 _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hb : Integrable (fun y : R3 => sinTest ζ ρ q (u - y)) (gaussianLaw 0 ((2 * τ) • D)) := by
    refine integrable_bdd_real (C := 1) (hcc.mul (by fun_prop)) fun y => ?_
    rw [sinTest, abs_mul]
    exact (mul_le_mul (abs_cut_le hζ0 hζ1 _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  unfold heatFlow
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul, ← integral_add]
  · congr 1
    ext y
    rw [cosTest, sinTest, mul_comm I (⟪q, u - y⟫ : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  · exact ha.ofReal
  · exact hb.ofReal.const_mul I

/-- **The cut-off character under the heat flow**: `|h_c + i h_s - e^{iq·u - τq·𝒟q}| ≤ 288 τ/ρ²` for `|u| ≤ ρ/4`. -/
lemma norm_heat_cut_sub_le {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {τ : ℝ} (hτ : 0 ≤ τ) {ζ : R3 → ℝ}
    (hζc : Continuous ζ) (hζ0 : ∀ y, 0 ≤ ζ y) (hζ1 : ∀ y, ζ y ≤ 1) (hζone : ∀ y, ‖y‖ ≤ 1 / 2 → ζ y = 1) {ρ : ℝ}
    (hρ : 0 < ρ) {u : R3} (hu : ‖u‖ ≤ ρ / 4) (q : R3) :
    ‖((heatFlow D (cosTest ζ ρ q) τ u : ℝ) : ℂ) + I * ((heatFlow D (sinTest ζ ρ q) τ u : ℝ) : ℂ) -
        cexp (I * (⟪q, u⟫ : ℂ) - ((τ * quadForm D q : ℝ) : ℂ))‖ ≤ 288 * τ / ρ ^ 2 := by
  set N := gaussianLaw 0 ((2 * τ) • D) with hN
  have : IsProbabilityMeasure N := by rw [hN]; unfold gaussianLaw; infer_instance
  have hS := posSemidef_of_goodDM hD hτ
  have hcc : Continuous fun y : R3 => ζ (ρ⁻¹ • (u - y)) := hζc.comp (by fun_prop)
  have hec : Continuous fun y : R3 => cexp (I * (⟪q, u - y⟫ : ℂ)) := by fun_prop
  have hnorm_e : ∀ y : R3, ‖cexp (I * (⟪q, u - y⟫ : ℂ))‖ = 1 := by
    intro y
    rw [Complex.norm_exp]
    simp
  have hi1 : Integrable (fun y : R3 => ((ζ (ρ⁻¹ • (u - y)) : ℝ) : ℂ) * cexp (I * (⟪q, u - y⟫ : ℂ))) N := by
    refine integrable_bdd (C := 1) ((Complex.continuous_ofReal.comp hcc).mul hec) fun y => ?_
    rw [norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_cut_le hζ0 hζ1 _
  have hi2 : Integrable (fun y : R3 => cexp (I * (⟪q, u - y⟫ : ℂ))) N :=
    integrable_bdd (C := 1) hec fun y => (hnorm_e y).le
  have hsq : Integrable (fun y : R3 => ‖y‖ ^ 2) N := by
    rw [hN]
    unfold gaussianLaw
    exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id
  rw [heat_cut_combo D τ hζc hζ0 hζ1, ← integral_char_gaussian hD hτ q u, ← integral_sub hi1 hi2]
  have hpt : ∀ y : R3, ‖((ζ (ρ⁻¹ • (u - y)) : ℝ) : ℂ) * cexp (I * (⟪q, u - y⟫ : ℂ)) - cexp (I * (⟪q, u - y⟫ : ℂ))‖ ≤
      16 / ρ ^ 2 * ‖y‖ ^ 2 := by
    intro y
    rw [← sub_one_mul, norm_mul, hnorm_e, mul_one]
    by_cases hy : ‖ρ⁻¹ • (u - y)‖ ≤ 1 / 2
    · rw [hζone _ hy]
      simp only [Complex.ofReal_one, sub_self, norm_zero]
      positivity
    · push Not at hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul, lt_div_iff₀ hρ] at hy
      have hy4 : ρ / 4 < ‖y‖ := by
        have := norm_sub_le u y
        have := norm_sub_norm_le u y
        linarith [norm_sub_rev u y, norm_le_insert' u y]
      have h1 : ‖((ζ (ρ⁻¹ • (u - y)) : ℝ) : ℂ) - 1‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hζ0 (ρ⁻¹ • (u - y)), hζ1 (ρ⁻¹ • (u - y))]
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
  calc ‖∫ y, (((ζ (ρ⁻¹ • (u - y)) : ℝ) : ℂ) * cexp (I * (⟪q, u - y⟫ : ℂ)) - cexp (I * (⟪q, u - y⟫ : ℂ))) ∂N‖
      ≤ ∫ y, 16 / ρ ^ 2 * ‖y‖ ^ 2 ∂N := norm_integral_le_of_norm_le (hsq.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = 16 / ρ ^ 2 * ∑ i, ((2 * τ) • D) i i := by rw [integral_const_mul, hN, integral_norm_sq_gaussian hS]
    _ ≤ 288 * τ / ρ ^ 2 := by
        have hsum : ∑ i, ((2 * τ) • D) i i ≤ 18 * τ := by
          simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          nlinarith [diag_le_of_goodDM hD 0, diag_le_of_goodDM hD 1, diag_le_of_goodDM hD 2]
        have hρ2 : 0 < ρ ^ 2 := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hρ2]
        linarith

end QD.Blocks
