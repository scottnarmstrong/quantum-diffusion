module

public import QD.Defs.M9.Tests
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Library: The smoothed triangle wave of §14.7 (§14.10)

`|φ| ≤ a/(2q^{1/3})`, `|φ'| ≤ 1`, `φ'` is Lipschitz with constant `10 q^{2/3} a^{-1} ∫|κ'|`, and the second order remainder.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Convolution

namespace QD.Lib.AltSlopes

lemma triangleWave_eq {P : ℝ} (hP : 0 < P) (t : ℝ) :
    triangleWave P t = -(P / 4) + P * |(t + P / 4) / P - round ((t + P / 4) / P)| := by
  unfold triangleWave
  set z := (t + P / 4) / P
  have h1 : |P * Int.fract z - P / 2| = P * |Int.fract z - 1 / 2| := by
    rw [show P * Int.fract z - P / 2 = P * (Int.fract z - 1 / 2) by ring, abs_mul, abs_of_pos hP]
  have h2 : |z - round z| = 1 / 2 - |Int.fract z - 1 / 2| := by
    rw [abs_sub_round_eq_min]
    rcases le_total (Int.fract z) (1 / 2) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      ring
  rw [h1, h2]
  ring

lemma abs_triangleWave_le {P : ℝ} (hP : 0 < P) (t : ℝ) : |triangleWave P t| ≤ P / 4 := by
  rw [triangleWave_eq hP, abs_le]
  have h1 := abs_sub_round ((t + P / 4) / P)
  have h2 := abs_nonneg ((t + P / 4) / P - round ((t + P / 4) / P))
  constructor <;> nlinarith

lemma abs_triangleWave_sub_le {P : ℝ} (hP : 0 < P) (s t : ℝ) :
    |triangleWave P s - triangleWave P t| ≤ |s - t| := by
  have key : ∀ x y : ℝ, |x - round x| - |y - round y| ≤ |x - y| := fun x y => by
    have := (round_le x (round y)).trans (abs_sub_le x y (round y))
    linarith
  have lip : ∀ x y : ℝ, |(|x - round x| - |y - round y|)| ≤ |x - y| := fun x y => by
    rw [abs_le]
    refine ⟨?_, key x y⟩
    have := key y x
    rw [abs_sub_comm y x] at this
    linarith
  have h := mul_le_mul_of_nonneg_left (lip ((s + P / 4) / P) ((t + P / 4) / P)) hP.le
  have e : P * |(s + P / 4) / P - (t + P / 4) / P| = |s - t| := by
    rw [show (s + P / 4) / P - (t + P / 4) / P = (s - t) / P by ring, abs_div, abs_of_pos hP]
    field_simp
  rw [e] at h
  rw [triangleWave_eq hP, triangleWave_eq hP]
  refine le_trans (le_of_eq ?_) h
  rw [show ∀ x y : ℝ, -(P / 4) + P * x - (-(P / 4) + P * y) = P * (x - y) from fun x y => by ring, abs_mul,
    abs_of_pos hP]

lemma continuous_triangleWave {P : ℝ} (hP : 0 < P) : Continuous (triangleWave P) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_triangleWave_sub_le hP s t

/-- Convolution of a compactly supported continuous weight with a bounded Lipschitz function. -/
lemma abs_conv_sub_le {k g : ℝ → ℝ} (hk : Continuous k) (hks : HasCompactSupport k) (hg : Continuous g)
    (hlip : ∀ s t, |g s - g t| ≤ |s - t|) (x y : ℝ) :
    |(∫ s, k s * g (x - s)) - ∫ s, k s * g (y - s)| ≤ (∫ s, |k s|) * |x - y| := by
  have hi : ∀ z, Integrable (fun s => k s * g (z - s)) := fun z =>
    (hk.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hks.mul_right
  rw [← integral_sub (hi x) (hi y), ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono ((hi x).sub (hi y)).abs
    ((hk.integrable_of_hasCompactSupport hks).abs.mul_const _) fun s => ?_)
  change |k s * g (x - s) - k s * g (y - s)| ≤ |k s| * |x - y|
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ((hlip _ _).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [sub_sub_sub_cancel_right]

section Kernel

variable {κ : ℝ → ℝ} {ρ : ℝ}

/-- The rescaled kernel. -/
noncomputable def kern (κ : ℝ → ℝ) (ρ s : ℝ) : ℝ :=
  ρ⁻¹ * κ (s / ρ)

lemma contDiff_kern (hκ : IsMollifierKernel κ) (ρ : ℝ) : ContDiff ℝ ∞ (kern κ ρ) :=
  contDiff_const.mul (hκ.1.comp (contDiff_id.div_const ρ))

lemma hasCompactSupport_kern (hκ : IsMollifierKernel κ) (hρ : 0 < ρ) : HasCompactSupport (kern κ ρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ρ) (b := ρ)) fun s hs => ?_
  have h : κ (s / ρ) ≠ 0 := fun h0 => hs (by rw [kern, h0, mul_zero])
  have := hκ.2.2.2 _ h
  rw [abs_div, abs_of_pos hρ, div_le_one hρ] at this
  exact abs_le.1 this

lemma integral_abs_kern (hκ : IsMollifierKernel κ) (hρ : 0 < ρ) : ∫ s, |kern κ ρ s| = 1 := by
  have h : ∀ s, |kern κ ρ s| = ρ⁻¹ * κ (s / ρ) := fun s =>
    abs_of_nonneg (mul_nonneg (inv_nonneg.2 hρ.le) (hκ.2.1 _))
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div, hκ.2.2.1, abs_of_pos hρ, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hρ.ne']

lemma integral_abs_deriv_kern (hκ : IsMollifierKernel κ) (hρ : 0 < ρ) :
    ∫ s, |deriv (kern κ ρ) s| = ρ⁻¹ * ∫ s, |deriv κ s| := by
  have hd : ∀ s, deriv (kern κ ρ) s = ρ⁻¹ * (deriv κ (s / ρ) * ρ⁻¹) := fun s => by
    have h1 : HasDerivAt (fun x => κ (x / ρ)) (deriv κ (s / ρ) * ρ⁻¹) s := by
      have h2 : HasDerivAt (fun x : ℝ => x / ρ) ρ⁻¹ s := by
        simpa [one_div] using (hasDerivAt_id s).div_const ρ
      exact ((hκ.1.differentiable (by simp)).differentiableAt.hasDerivAt).comp s h2
    exact (h1.const_mul ρ⁻¹).deriv
  have h : ∀ s, |deriv (kern κ ρ) s| = ρ⁻¹ * ρ⁻¹ * |deriv κ (s / ρ)| := fun s => by
    rw [hd, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hρ)]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun s => |deriv κ s|), abs_of_pos hρ, smul_eq_mul]
  field_simp

end Kernel

/-- The bounds on the smoothed triangle wave. -/
lemma wave_facts {κ : ℝ → ℝ} (hκ : IsMollifierKernel κ) {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (∀ t, |smoothedTriangle κ a q t| ≤ a / (2 * q ^ (1 / 3 : ℝ))) ∧
      Differentiable ℝ (smoothedTriangle κ a q) ∧ (∀ t, |deriv (smoothedTriangle κ a q) t| ≤ 1) ∧
      ∀ s t, |deriv (smoothedTriangle κ a q) s - deriv (smoothedTriangle κ a q) t| ≤
        10 * q ^ (2 / 3 : ℝ) / a * (∫ u, |deriv κ u|) * |s - t| := by
  set ρ := a / (10 * q ^ (2 / 3 : ℝ)) with hρdef
  set P := 2 * a / q ^ (1 / 3 : ℝ) with hPdef
  have hq23 : (0 : ℝ) < q ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hq _
  have hq13 : (0 : ℝ) < q ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hq _
  have hρ : 0 < ρ := by positivity
  have hP : 0 < P := by positivity
  set k := kern κ ρ
  set T := triangleWave P
  have hk : ContDiff ℝ ∞ k := contDiff_kern hκ ρ
  have hks : HasCompactSupport k := hasCompactSupport_kern hκ hρ
  have hT : Continuous T := continuous_triangleWave hP
  have hφ : ∀ t, smoothedTriangle κ a q t = ∫ s, k s * T (t - s) := fun t => rfl
  have hφ' : smoothedTriangle κ a q = fun t => ∫ s, k s * T (t - s) := funext hφ
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  have hder : ∀ t, HasDerivAt (smoothedTriangle κ a q) (∫ s, deriv k s * T (t - s)) t := fun t => by
    rw [hφ']
    exact hks.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hk1
      hT.locallyIntegrable t
  have hbound : ∀ t, |smoothedTriangle κ a q t| ≤ P / 4 := fun t => by
    have hi : Integrable (fun s => k s * T (t - s)) :=
      (hk.continuous.mul (hT.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hks.mul_right
    have hki := (hk.continuous.integrable_of_hasCompactSupport (μ := volume) hks).abs
    rw [hφ]
    refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (hki.mul_const (P / 4)) fun s => ?_).trans ?_)
    · change |k s * T (t - s)| ≤ |k s| * (P / 4)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_triangleWave_le hP _) (abs_nonneg _)
    · rw [integral_mul_const, integral_abs_kern hκ hρ, one_mul]
  have hlip : ∀ s t, |smoothedTriangle κ a q s - smoothedTriangle κ a q t| ≤ |s - t| := fun s t => by
    rw [hφ, hφ]
    have := abs_conv_sub_le hk.continuous hks hT (abs_triangleWave_sub_le hP) s t
    rwa [integral_abs_kern hκ hρ, one_mul] at this
  refine ⟨fun t => (hbound t).trans (le_of_eq ?_), fun t => (hder t).differentiableAt, fun t => ?_, fun s t => ?_⟩
  · rw [hPdef]
    ring
  · have hL : LipschitzWith 1 (smoothedTriangle κ a q) := LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact hlip s t
    have := norm_deriv_le_of_lipschitz (x₀ := t) hL
    rwa [Real.norm_eq_abs, NNReal.coe_one] at this
  · rw [(hder s).deriv, (hder t).deriv]
    have hdk : Continuous (deriv k) := hk1.continuous_deriv_one
    have := abs_conv_sub_le hdk hks.deriv hT (abs_triangleWave_sub_le hP) s t
    rw [integral_abs_deriv_kern hκ hρ] at this
    refine this.trans (le_of_eq ?_)
    rw [hρdef, inv_div]

/-- The second order remainder of a function with Lipschitz derivative. -/
lemma abs_taylor_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ s t, |deriv f s - deriv f t| ≤ L * |s - t|) (x d : ℝ) :
    |f (x + d) - f x - d * deriv f x| ≤ L * d ^ 2 := by
  have hg : ∀ y ∈ Set.uIcc x (x + d), DifferentiableAt ℝ (fun y => f y - y * deriv f x) y := fun y _ =>
    (hf y).sub (differentiableAt_id.mul_const _)
  have hb : ∀ y ∈ Set.uIcc x (x + d), ‖deriv (fun y => f y - y * deriv f x) y‖ ≤ L * |d| := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => y * deriv f x) (deriv f x) y := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id y).mul_const (deriv f x)
    have hd : HasDerivAt (fun y => f y - y * deriv f x) (deriv f y - deriv f x) y := (hf y).hasDerivAt.fun_sub h1
    rw [hd.deriv, Real.norm_eq_abs]
    refine (h y x).trans (mul_le_mul_of_nonneg_left ?_ hL)
    have := Set.abs_sub_left_of_mem_uIcc hy
    rwa [add_sub_cancel_left] at this
  have := (convex_uIcc x (x + d)).norm_image_sub_le_of_norm_deriv_le hg hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at this
  rw [← sq_abs d, sq, ← mul_assoc]
  refine le_trans (le_of_eq ?_) this
  congr 1
  ring

end QD.Lib.AltSlopes
