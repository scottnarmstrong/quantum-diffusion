module

public import QD.Defs.M15.Upsilon
public import QD.Lib.FourierProfile
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proposition 21.1: the auxiliary window `f` and its Fourier transform

Source: ("Let `f` be a nonzero real auxiliary window in `C^∞_c((-1,1))`"). We fix a smooth bump `f`,
supported in `[-1/2, 1/2]`, equal to `1` near `0`, and record the facts about `f̂(ω) = ∫ e^{-iωθ} f(θ) dθ` used in Steps 2-3:
the bound `|f̂(ω)| ≤ C (1 + ω²)⁻¹` (two integrations by parts, through Mathlib's `fourier_iteratedDeriv`), continuity, the
integrability of `|f̂|²` and `|f̂(ω)|² |ω|`, and `∫ |f̂|² > 0`.
-/

@[expose] public section

open MeasureTheory Complex Real FourierTransform
open scoped ContDiff

namespace QD.Blocks

/-- The bump underlying the window. -/
noncomputable def windowBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The auxiliary window `f` (proof of Proposition 21.1). -/
noncomputable def window : ℝ → ℝ :=
  fun θ => windowBump θ

/-- The window as a complex function. -/
noncomputable def windowC : ℝ → ℂ :=
  fun θ => (window θ : ℂ)

/-- `f̂ = fourierR f`. -/
noncomputable def fhat (s : ℝ) : ℂ :=
  fourierR windowC s

lemma contDiff_window : ContDiff ℝ ∞ window :=
  windowBump.contDiff

lemma window_nonneg (θ : ℝ) : 0 ≤ window θ :=
  windowBump.nonneg

lemma window_le_one (θ : ℝ) : window θ ≤ 1 :=
  windowBump.le_one

lemma window_zero : window 0 = 1 :=
  windowBump.one_of_mem_closedBall (by simp [windowBump])

lemma continuous_window : Continuous window :=
  windowBump.continuous

lemma tsupport_window : tsupport window = Metric.closedBall 0 (1 / 2) :=
  windowBump.tsupport_eq

lemma tsupport_window_subset : tsupport window ⊆ Set.Ioo (-1) 1 := by
  rw [tsupport_window]
  intro θ hθ
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hθ
  constructor <;> linarith [abs_le.1 hθ]

lemma hasCompactSupport_window : HasCompactSupport window :=
  windowBump.hasCompactSupport

lemma integral_window_sq_pos : 0 < ∫ θ, window θ ^ 2 := by
  have hc : Continuous fun θ => window θ ^ 2 := continuous_window.pow 2
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (fun θ => sq_nonneg _) (x := 0) ?_
  · exact hasCompactSupport_window.mul_left
  · simp [window_zero]

lemma contDiff_windowC : ContDiff ℝ ∞ windowC :=
  Complex.ofRealCLM.contDiff.comp contDiff_window

lemma hasCompactSupport_windowC : HasCompactSupport windowC :=
  hasCompactSupport_window.comp_left Complex.ofReal_zero

lemma integrable_iteratedDeriv_windowC (n : ℕ) : Integrable (iteratedDeriv n windowC) := by
  have hc : Continuous (iteratedDeriv n windowC) := contDiff_windowC.continuous_iteratedDeriv n (by simp)
  refine hc.integrable_of_hasCompactSupport ?_
  have h := hasCompactSupport_windowC.iteratedFDeriv (𝕜 := ℝ) n
  refine h.mono' fun x hx => subset_tsupport _ ?_
  intro h0
  apply hx
  simp [iteratedDeriv_eq_iteratedFDeriv, h0]

lemma norm_fourierR_le (g : ℝ → ℂ) (w : ℝ) : ‖fourierR g w‖ ≤ ∫ θ, ‖g θ‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  ext θ
  rw [norm_smul, Complex.norm_exp]
  simp

/-- Two integrations by parts: `fourierR (g'') w = -w² fourierR g w`. -/
lemma fourierR_iteratedDeriv_two (w : ℝ) :
    fourierR (iteratedDeriv 2 windowC) w = -((w : ℂ) ^ 2) * fourierR windowC w := by
  rw [QD.Lib.FourierProfile.fourierR_eq, QD.Lib.FourierProfile.fourierR_eq,
    fourier_iteratedDeriv (N := 2) (contDiff_windowC.of_le (by norm_cast))
      (fun n _ => integrable_iteratedDeriv_windowC n) le_rfl]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change (2 * (π : ℂ) * I * ((w / (2 * π) : ℝ) : ℂ)) ^ 2 * 𝓕 windowC (w / (2 * π)) = _
  congr 1
  push_cast
  field_simp
  rw [I_sq]
  ring

/-- The constant of the bound on `f̂`. -/
noncomputable def cWin : ℝ :=
  (∫ θ, ‖windowC θ‖) + ∫ θ, ‖iteratedDeriv 2 windowC θ‖

/-- `|f̂(w)| (1 + w²) ≤ C`. -/
lemma norm_fhat_mul_le (w : ℝ) : ‖fhat w‖ * (1 + w ^ 2) ≤ cWin := by
  have h1 := norm_fourierR_le windowC w
  have h2 := norm_fourierR_le (iteratedDeriv 2 windowC) w
  rw [fourierR_iteratedDeriv_two, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  unfold fhat cWin
  nlinarith

lemma norm_fhat_le (w : ℝ) : ‖fhat w‖ ≤ cWin * (1 + w ^ 2)⁻¹ := by
  have hpos : 0 < 1 + w ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  exact norm_fhat_mul_le w

lemma continuous_fhat : Continuous fhat := by
  unfold fhat fourierR
  refine continuous_of_dominated (bound := fun θ => ‖windowC θ‖) (fun w => ?_) (fun w => ?_) ?_ ?_
  · exact ((by fun_prop : Continuous fun θ : ℝ => cexp (-(I * (w : ℂ) * (θ : ℂ)))).smul
      contDiff_windowC.continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ => ?_
    rw [norm_smul, Complex.norm_exp]
    simp
  · exact (integrable_iteratedDeriv_windowC 0).norm
  · refine Filter.Eventually.of_forall fun θ => ?_
    exact (by fun_prop : Continuous fun x : ℝ => cexp (-(I * (x : ℂ) * (θ : ℂ)))).smul continuous_const

lemma norm_fhat_sq_le (w : ℝ) : ‖fhat w‖ ^ 2 ≤ cWin ^ 2 * (1 + w ^ 2)⁻¹ := by
  have h := norm_fhat_le w
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have hle : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hi0 : 0 ≤ (1 + w ^ 2)⁻¹ := by positivity
  calc ‖fhat w‖ ^ 2 ≤ (cWin * (1 + w ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = cWin ^ 2 * (1 + w ^ 2)⁻¹ * (1 + w ^ 2)⁻¹ := by ring
    _ ≤ cWin ^ 2 * (1 + w ^ 2)⁻¹ * 1 := by gcongr
    _ = _ := by ring

lemma norm_fhat_sq_mul_abs_le (w : ℝ) : ‖fhat w‖ ^ 2 * |w| ≤ cWin ^ 2 * (1 + w ^ 2)⁻¹ := by
  have h := norm_fhat_le w
  have hpos : 0 < 1 + w ^ 2 := by positivity
  have habs : |w| ≤ 1 + w ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
  calc ‖fhat w‖ ^ 2 * |w| ≤ (cWin * (1 + w ^ 2)⁻¹) ^ 2 * (1 + w ^ 2) := by
        gcongr
    _ = cWin ^ 2 * (1 + w ^ 2)⁻¹ := by field_simp

lemma integrable_fhat_sq : Integrable fun w => ‖fhat w‖ ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul (cWin ^ 2)).mono' ?_ ?_
  · exact (continuous_fhat.norm.pow 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_fhat_sq_le w

lemma integrable_fhat_sq_mul_abs : Integrable fun w => ‖fhat w‖ ^ 2 * |w| := by
  refine (integrable_inv_one_add_sq.const_mul (cWin ^ 2)).mono' ?_ ?_
  · exact ((continuous_fhat.norm.pow 2).mul continuous_abs).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_fhat_sq_mul_abs_le w

lemma fhat_zero : fhat 0 = ((∫ θ, window θ : ℝ) : ℂ) := by
  unfold fhat fourierR windowC
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]
  exact integral_ofReal

lemma integral_window_pos : 0 < ∫ θ, window θ := by
  refine continuous_window.integral_pos_of_hasCompactSupport_nonneg_nonzero hasCompactSupport_window window_nonneg
    (x := 0) ?_
  simp [window_zero]

/-- `∫ |f̂|² > 0`. -/
lemma integral_fhat_sq_pos : 0 < ∫ w, ‖fhat w‖ ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun w => sq_nonneg _) integrable_fhat_sq]
  have hopen : IsOpen (Function.support fun w => ‖fhat w‖ ^ 2) :=
    (continuous_fhat.norm.pow 2).isOpen_support
  refine hopen.measure_pos volume ⟨0, ?_⟩
  rw [Function.mem_support, fhat_zero, Complex.norm_real, Real.norm_eq_abs]
  exact pow_ne_zero 2 (abs_pos.2 integral_window_pos.ne').ne'

end QD.Blocks
