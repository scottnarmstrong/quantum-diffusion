module

public import UnboundedSpectral.Proofs.SpectralMeasureUnique.Poisson
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniqueness of a finite measure on `ℝ` with a given Stieltjes transform

For a finite measure `μ` on `ℝ`, `S_μ(z) = ∫ (t - z)⁻¹ dμ(t)`. Fubini relates the Poisson smoothing of an integrable continuous
`f` to `π⁻¹ ∫ f(E) Im S_μ(E + iη) dE`; the uniform convergence of the smoothing (`tendsto_poissonSmooth_uniformly`) gives weak
Stieltjes–Perron inversion `π⁻¹ ∫ f(E) Im S_μ(E + iη) dE → ∫ f dμ` for continuous compactly supported `f`, and finite measures
with equal transforms on the upper half-plane are equal (`ext_of_stieltjes_eq`).

Adapted from an unpublished Lean project of S. Armstrong and A. Loher (same Lean and Mathlib pin), restricted to what the
uniqueness needs.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology Set

namespace UnboundedSpectral.SpectralMeasureUnique

/-- The Stieltjes transform `S_μ(z) = ∫ (t - z)⁻¹ dμ(t)` of a measure on `ℝ`. -/
noncomputable def stieltjes (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t, ((t : ℂ) - z)⁻¹ ∂μ

private theorem im_inv_ofReal_sub (t E η : ℝ) :
    (((t : ℂ) - (E + η * I))⁻¹).im = η / ((t - E) ^ 2 + η ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [sub_im, ofReal_im, add_im, mul_im, I_re, I_im, ofReal_re, sub_re, add_re, mul_re]
  ring_nf

private theorem norm_inv_ofReal_sub_le {z : ℂ} (hz : 0 < z.im) (t : ℝ) : ‖((t : ℂ) - z)⁻¹‖ ≤ 1 / z.im := by
  rw [norm_inv, one_div]
  apply inv_anti₀ hz
  have := Complex.abs_im_le_norm ((t : ℂ) - z)
  simp only [sub_im, ofReal_im, zero_sub, abs_neg] at this
  rwa [abs_of_pos hz] at this

theorem integrable_inv_ofReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ => ((t : ℂ) - z)⁻¹) μ :=
  ⟨(Complex.measurable_ofReal.sub_const z).inv.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1 / z.im) (Eventually.of_forall (norm_inv_ofReal_sub_le hz))⟩

/-- `Im S_μ(E + iη) / π = ∫ P_η(t - E) dμ(t)`, with the kernel on the right times `π`. -/
private theorem im_stieltjes_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (stieltjes μ (E + η * I)).im = ∫ t, Real.pi * poissonKernel η (t - E) ∂μ := by
  have hi := integrable_inv_ofReal_sub μ (z := (E : ℂ) + η * I) (by simpa using hη)
  have h := integral_im (𝕜 := ℂ) hi
  simp only [RCLike.im_to_complex] at h
  rw [stieltjes, ← h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (((t : ℂ) - (E + η * I))⁻¹).im = Real.pi * poissonKernel η (t - E)
  rw [im_inv_ofReal_sub, poissonKernel]
  have : (0 : ℝ) < Real.pi := Real.pi_pos
  by_cases h0 : (t - E) ^ 2 + η ^ 2 = 0
  · rw [h0]; simp
  · field_simp

/-- Integrability on `volume.prod μ` of `(E, t) ↦ f E · P_η(t − E)` for integrable continuous `f`. -/
private theorem integrable_poissonKernel_prod (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (hfi : Integrable f) {η : ℝ} (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ => f p.1 * poissonKernel η (p.2 - p.1)) (volume.prod μ) := by
  have hle : ∀ x, poissonKernel η x ≤ 1 / (Real.pi * η) := fun x => by
    unfold poissonKernel
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos this hη, sq_nonneg x, mul_nonneg (mul_pos this hη).le (sq_nonneg x)]
  have hb : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * (1 / (Real.pi * η))) (volume.prod μ) :=
    hfi.norm.mul_prod (integrable_const (1 / (Real.pi * η)))
  refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
  · have : Continuous fun x : ℝ => poissonKernel η x := by
      unfold poissonKernel; fun_prop (disch := intro x; positivity)
    exact (hf.comp continuous_fst |>.mul (this.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hη.le _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hle _) (abs_nonneg _)

private theorem integral_comm_poissonKernel (f : ℝ → ℝ) (η t : ℝ) :
    ∫ x, f (t - x) * poissonKernel η x = ∫ E, f E * poissonKernel η (t - E) := by
  have := integral_sub_left_eq_self (fun E : ℝ => f E * poissonKernel η (t - E)) volume t
  simp only [sub_sub_cancel] at this
  exact this

private theorem integral_poissonSmooth_eq (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (hfi : Integrable f) {η : ℝ} (hη : 0 < η) :
    ∫ t, (∫ x, f (t - x) * poissonKernel η x) ∂μ = ∫ E, f E * (stieltjes μ (E + η * I)).im / Real.pi := by
  have h2 : ∀ E, f E * (stieltjes μ (E + η * I)).im / Real.pi = ∫ t, f E * poissonKernel η (t - E) ∂μ := by
    intro E
    rw [im_stieltjes_eq μ E hη, integral_const_mul, integral_const_mul]
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    field_simp
  simp only [integral_comm_poissonKernel f η, h2]
  exact (integral_integral_swap (f := fun E t : ℝ => f E * poissonKernel η (t - E))
    (integrable_poissonKernel_prod μ hf hfi hη)).symm

private theorem integrable_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (hfi : Integrable f) {η : ℝ} (hη : 0 < η) :
    Integrable (fun t => ∫ x, f (t - x) * poissonKernel η x) μ := by
  simp only [integral_comm_poissonKernel f η]
  exact (integrable_poissonKernel_prod μ hf hfi hη).integral_prod_right

/-- Weak Stieltjes–Perron inversion for continuous compactly supported `f`. -/
theorem tendsto_integral_im_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun η : ℝ => ∫ E, f E * (stieltjes μ (E + η * I)).im / Real.pi) (𝓝[>] 0) (𝓝 (∫ t, f t ∂μ)) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have hU := tendsto_poissonSmooth_uniformly (hfc.uniformContinuous_of_continuous hf)
    (C := C) (fun t => by simpa only [Real.norm_eq_abs] using hC t)
  have hfμ : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  refine Tendsto.congr' ?_ ?_ (f₁ := fun η : ℝ => ∫ t, (∫ x, f (t - x) * poissonKernel η x) ∂μ)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_poissonSmooth_eq μ hf hfi hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hδ : 0 < ε / (μ.real univ + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hU _ hδ, self_mem_nhdsWithin] with η h hη
  rw [dist_eq_norm, ← integral_sub (integrable_poissonSmooth μ hf hfi hη) hfμ]
  have hb := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun t => (∫ x, f (t - x) * poissonKernel η x) - f t) (C := ε / (μ.real univ + 1))
    (Eventually.of_forall fun t => by
      have := h t
      rw [dist_eq_norm, norm_sub_rev] at this
      exact this.le)
  refine lt_of_le_of_lt hb ?_
  calc ε / (μ.real univ + 1) * μ.real univ < ε / (μ.real univ + 1) * (μ.real univ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := by field_simp

/-- A continuous trapezoidal cutoff, equal to `1` on `[-n, n]`, vanishing outside `(-(n+1), n+1)`, with values in `[0, 1]`. -/
private noncomputable def trapezoidCutoff (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - |x|))

private theorem continuous_trapezoidCutoff (n : ℕ) : Continuous (trapezoidCutoff n) := by
  unfold trapezoidCutoff; fun_prop

private theorem trapezoidCutoff_eq_zero {n : ℕ} {x : ℝ} (hx : (n : ℝ) + 1 ≤ |x|) : trapezoidCutoff n x = 0 := by
  unfold trapezoidCutoff
  exact max_eq_left (min_le_of_right_le (by linarith))

private theorem trapezoidCutoff_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ n) : trapezoidCutoff n x = 1 := by
  unfold trapezoidCutoff
  rw [min_eq_left (by linarith)]
  exact max_eq_right zero_le_one

private theorem hasCompactSupport_mul_trapezoidCutoff (n : ℕ) {g : ℝ → ℝ} :
    HasCompactSupport fun x => g x * trapezoidCutoff n x := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) fun x hx => ?_
  have : (n : ℝ) + 1 ≤ |x| := by
    by_contra h
    rw [not_le, abs_lt] at h
    exact hx ⟨h.1.le, h.2.le⟩
  rw [trapezoidCutoff_eq_zero this, mul_zero]

private theorem ext_of_integral_eq_compactSupport {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∫ t, f t ∂μ = ∫ t, f t ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have key : ∀ m : Measure ℝ, [IsFiniteMeasure m] →
      Tendsto (fun n : ℕ => ∫ t, g t * trapezoidCutoff n t ∂m) atTop (𝓝 (∫ t, g t ∂m)) := by
    intro m _
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · exact (g.continuous.mul (continuous_trapezoidCutoff n)).aestronglyMeasurable
    · rw [norm_mul]
      calc ‖g t‖ * ‖trapezoidCutoff n t‖ ≤ ‖g‖ * 1 := by
            refine mul_le_mul (g.norm_coe_le_norm t) ?_ (norm_nonneg _) (norm_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (min_le_left _ _)
        _ = ‖g‖ := mul_one _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
      rw [trapezoidCutoff_eq_one ((Nat.le_ceil _).trans (by exact_mod_cast hn)), mul_one]
  refine tendsto_nhds_unique (key μ) ((key ν).congr fun n => ?_)
  exact (h _ (g.continuous.mul (continuous_trapezoidCutoff n)) (hasCompactSupport_mul_trapezoidCutoff n)).symm

/-- **Stieltjes uniqueness**: finite measures on `ℝ` with equal Stieltjes transforms on the upper half-plane are equal. -/
theorem ext_of_stieltjes_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → stieltjes μ z = stieltjes ν z) : μ = ν := by
  refine ext_of_integral_eq_compactSupport fun f hf hfc => ?_
  refine tendsto_nhds_unique (tendsto_integral_im_stieltjes μ hf hfc) ?_
  refine (tendsto_integral_im_stieltjes ν hf hfc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  refine integral_congr_ae (Eventually.of_forall fun E => ?_)
  simp only [h (E + η * I) (by simpa using hη)]

end UnboundedSpectral.SpectralMeasureUnique
