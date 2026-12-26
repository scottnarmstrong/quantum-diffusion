module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 21.4, Step 1: the pointwise error of the Poisson approximation

For a bounded Lipschitz function `f` vanishing outside `[-1, 1]` (there
`f(θ) = χ₂(θ)e^{-ir²δtθ}`), the Poisson average `P_ε f(θ) = π⁻¹ ∫ (1 + u²)⁻¹ f(θ + εu) du` of width `ε` differs from `f` at `θ'` by at most
`C (1 + |θ'|)⁻¹ (√(BLε) + Bε)`: near the support by integrating `min(2B, Lε|u|) ≤ √(2BLε|u|)` against the Cauchy weight, and
for `|θ'| ≥ 2` by the support of `f`.
-/

@[expose] public section

open MeasureTheory Real

namespace QD.Narrow

/-- `(1 + u²)⁻¹ √(1 + |u|) ≤ 2 (1 + |u|)^{-3/2}`. -/
lemma weight_le (u : ℝ) : (1 + u ^ 2)⁻¹ * √(1 + |u|) ≤ 2 * (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  set v : ℝ := 1 + |u| with hv
  have hv1 : 1 ≤ v := by rw [hv]; linarith only [abs_nonneg u]
  have hv0 : 0 < v := by linarith only [hv1]
  have hs : √v * √v = v := Real.mul_self_sqrt hv0.le
  have hs0 : 0 < √v := Real.sqrt_pos.2 hv0
  have e : v ^ (-(3 / 2 : ℝ)) = (v * √v)⁻¹ := by
    rw [Real.rpow_neg hv0.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hv0.le (by norm_num)]
    norm_num
  rw [e]
  have h2 : v ^ 2 ≤ 2 * (1 + u ^ 2) := by
    rw [hv]
    nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
  have hu : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv 2, le_div_iff₀ (mul_pos hv0 hs0)]
  have e2 : (1 + u ^ 2)⁻¹ * √v * (v * √v) = (1 + u ^ 2)⁻¹ * v ^ 2 :=
    calc (1 + u ^ 2)⁻¹ * √v * (v * √v) = (1 + u ^ 2)⁻¹ * (v * (√v * √v)) := by ring
      _ = (1 + u ^ 2)⁻¹ * v ^ 2 := by rw [hs, ← sq]
  rw [e2, inv_mul_le_iff₀ hu]
  linarith only [h2]

/-- The weight `(1 + u²)⁻¹ √(1 + |u|)` is integrable. -/
lemma integrable_weight : Integrable fun u : ℝ => (1 + u ^ 2)⁻¹ * √(1 + |u|) := by
  have hi : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (by norm_num)
  refine (hi.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact weight_le u

variable {f : ℝ → ℂ} {B L ε : ℝ}

/-- `f(θ) - P_ε f(θ) = π⁻¹ ∫ (1 + u²)⁻¹ (f(θ) - f(θ + εu)) du`. -/
lemma sub_poissonAvg_eq (hf : Continuous f) (hB : ∀ s, ‖f s‖ ≤ B) (ε θ : ℝ) :
    f θ - (π⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u) = (π⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • (f θ - f (θ + ε * u)) := by
  have hc : Continuous fun u : ℝ => (1 + u ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun u => by positivity
  have h1 : Integrable fun u : ℝ => (1 + u ^ 2)⁻¹ • f θ := integrable_inv_one_add_sq.smul_const _
  have h2 : Integrable fun u : ℝ => (1 + u ^ 2)⁻¹ • f (θ + ε * u) := by
    refine (integrable_inv_one_add_sq.mul_const B).mono' (hc.smul (hf.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  simp only [smul_sub]
  rw [integral_sub h1 h2, integral_smul_const, integral_univ_inv_one_add_sq, smul_sub, smul_smul,
    inv_mul_cancel₀ Real.pi_ne_zero, one_smul]

/-- **Near the support**: `‖f(θ) - P_ε f(θ)‖ ≤ π⁻¹ K √(2BLε)`, `K = ∫ (1 + u²)⁻¹ √(1 + |u|) du`. -/
lemma norm_sub_poissonAvg_le_near (hf : Continuous f) (hB : ∀ s, ‖f s‖ ≤ B) (hL0 : 0 ≤ L)
    (hL : ∀ s t, ‖f s - f t‖ ≤ L * |s - t|) (hε : 0 ≤ ε) (θ : ℝ) :
    ‖f θ - (π⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u)‖ ≤
      π⁻¹ * ((∫ u : ℝ, (1 + u ^ 2)⁻¹ * √(1 + |u|)) * √(2 * B * L * ε)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rw [sub_poissonAvg_eq hf hB, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 Real.pi_pos.le)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (integrable_weight.mul_const _) (ae_of_all _ fun u => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set z := ‖f θ - f (θ + ε * u)‖ with hz
  have hz0 : 0 ≤ z := norm_nonneg _
  have hz1 : z ≤ 2 * B := (norm_sub_le _ _).trans (by linarith only [hB θ, hB (θ + ε * u)])
  have hz2 : z ≤ L * (ε * |u|) := by
    refine (hL _ _).trans_eq ?_
    rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hε]
  have hsq : z ≤ √(2 * B * L * ε * |u|) := by
    refine Real.le_sqrt_of_sq_le ?_
    have k := mul_le_mul hz1 hz2 hz0 (by positivity)
    nlinarith only [k]
  refine hsq.trans ?_
  rw [mul_comm (√(1 + |u|)), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ 2 * B * L * ε := by positivity
  nlinarith only [this, abs_nonneg u]

/-- **Away from the support**: for `|θ| ≥ 2`, `‖∫ (1 + u²)⁻¹ f(θ + εu) du‖ ≤ 8Bε/θ²`. -/
lemma norm_integral_far_le (hB : ∀ s, ‖f s‖ ≤ B) (hsupp : ∀ s, 1 < |s| → f s = 0)
    (hε : 0 < ε) {θ : ℝ} (hθ : 2 ≤ |θ|) :
    ‖∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u)‖ ≤ 8 * B * ε / θ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hθ2 : 0 < θ ^ 2 := by have := abs_pos.1 (by linarith only [hθ] : (0 : ℝ) < |θ|); positivity
  set S : Set ℝ := Set.Icc ((-1 - θ) / ε) ((1 - θ) / ε) with hS
  set c : ℝ := B * (4 * ε ^ 2 / θ ^ 2) with hc
  have hgi : Integrable (S.indicator fun _ => c) :=
    (integrableOn_const (by rw [hS, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  refine (norm_integral_le_of_norm_le hgi (ae_of_all _ fun u => ?_)).trans_eq ?_
  · by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu, norm_smul, Real.norm_of_nonneg (by positivity), hc]
      have h1 : |θ + ε * u| ≤ 1 := by
        rw [hS, Set.mem_Icc, div_le_iff₀ hε, le_div_iff₀ hε] at hu
        rw [abs_le]
        constructor <;> linarith only [hu.1, hu.2]
      have h2 : |θ| ≤ 2 * (ε * |u|) := by
        have k := abs_sub_abs_le_abs_sub θ (-(ε * u))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hε] at k
        linarith only [k, h1, hθ]
      have h3 : (1 + u ^ 2)⁻¹ ≤ 4 * ε ^ 2 / θ ^ 2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
        have k : θ ^ 2 ≤ (2 * (ε * |u|)) ^ 2 := by
          rw [← sq_abs θ]
          exact pow_le_pow_left₀ (abs_nonneg θ) h2 2
        rw [mul_pow, mul_pow, sq_abs] at k
        nlinarith only [k, sq_nonneg ε]
      calc (1 + u ^ 2)⁻¹ * ‖f (θ + ε * u)‖ ≤ 4 * ε ^ 2 / θ ^ 2 * B :=
            mul_le_mul h3 (hB _) (norm_nonneg _) (by positivity)
        _ = B * (4 * ε ^ 2 / θ ^ 2) := mul_comm _ _
    · rw [Set.indicator_of_notMem hu]
      have h1 : 1 < |θ + ε * u| := by
        by_contra hcon
        push Not at hcon
        rw [abs_le] at hcon
        refine hu ?_
        rw [hS, Set.mem_Icc, div_le_iff₀ hε, le_div_iff₀ hε]
        constructor <;> linarith only [hcon.1, hcon.2]
      rw [hsupp _ h1, smul_zero, norm_zero]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (div_le_div_of_nonneg_right (by linarith only) hε.le), smul_eq_mul, hc]
    field_simp
    ring

/-- **The Poisson error with quadratic decay**: `‖f(θ) - P_ε f(θ)‖ ≤ 5(π⁻¹K√(2BLε) + 8Bε)/(1 + θ²)`, for `f` as in
`norm_sub_poisson_le`. -/
lemma norm_sub_poisson_le_sq (hf : Continuous f) (hB : ∀ s, ‖f s‖ ≤ B) (hL0 : 0 ≤ L)
    (hL : ∀ s t, ‖f s - f t‖ ≤ L * |s - t|) (hsupp : ∀ s, 1 < |s| → f s = 0) (hε : 0 < ε) (θ : ℝ) :
    ‖f θ - (π⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u)‖ ≤
      5 * (π⁻¹ * ((∫ u : ℝ, (1 + u ^ 2)⁻¹ * √(1 + |u|)) * √(2 * B * L * ε)) + 8 * B * ε) / (1 + θ ^ 2) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK : 0 ≤ ∫ u : ℝ, (1 + u ^ 2)⁻¹ * √(1 + |u|) := integral_nonneg fun u => by positivity
  have hπ : 0 ≤ π⁻¹ := inv_nonneg.2 Real.pi_pos.le
  have hθ0 : 0 < 1 + θ ^ 2 := by positivity
  have h8 : 0 ≤ 8 * B * ε := by positivity
  have hP : 0 ≤ π⁻¹ * ((∫ u : ℝ, (1 + u ^ 2)⁻¹ * √(1 + |u|)) * √(2 * B * L * ε)) := by positivity
  rw [le_div_iff₀ hθ0]
  by_cases hθ : |θ| < 2
  · have k := norm_sub_poissonAvg_le_near hf hB hL0 hL hε.le θ
    have hθ2 : θ ^ 2 < 4 := by rw [← sq_abs]; nlinarith only [hθ, abs_nonneg θ]
    nlinarith only [k, h8, hP, hθ2, norm_nonneg (f θ - (π⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u))]
  · push Not at hθ
    rw [hsupp θ (by linarith only [hθ]), zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hπ]
    have k := norm_integral_far_le hB hsupp hε hθ
    have hθ4 : 4 ≤ θ ^ 2 := by rw [← sq_abs]; nlinarith only [hθ]
    have hπ1 : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [pi_gt_three])
    have hq : 8 * B * ε / θ ^ 2 * (1 + θ ^ 2) ≤ 10 * B * ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hθ4])]
      nlinarith only [hθ4, h8]
    have hI := norm_nonneg (∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u))
    calc π⁻¹ * ‖∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (θ + ε * u)‖ * (1 + θ ^ 2)
        ≤ 1 * (8 * B * ε / θ ^ 2) * (1 + θ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hπ1 k hI zero_le_one) hθ0.le
      _ ≤ 10 * B * ε := by rw [one_mul]; exact hq
      _ ≤ _ := by linarith only [hP, h8]

end QD.Narrow
