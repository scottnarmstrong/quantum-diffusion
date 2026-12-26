module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftProcess

import QD.Proofs.FollmerDrift.BridgeLiftFreeze
import QD.Proofs.FollmerDrift.FollmerBrownian
import QD.Proofs.FollmerDrift.FollmerGaussianIntegration
import QD.Proofs.FollmerDrift.FollmerHeatBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer
open scoped ENNReal NNReal

namespace QD.FollmerDrift.Lit.Foellmer

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}
  {χ : EuclideanSpace ℝ ι → ℝ}

/-- The conditional characteristic function of the increment over `[r, r']` given `W_r = x`. -/
noncomputable def incrementCharKernel {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (r r' : unitInterval) (θ x : EuclideanSpace ℝ ι) : ℂ :=
  (((heatDensity f r x).toReal : ℝ) : ℂ)⁻¹ *
    ∫ y, (((heatDensity f r' (x + y)).toReal : ℝ) : ℂ) *
        Complex.exp (((inner ℝ y θ : ℝ) : ℂ) * Complex.I)
      ∂(gaussianVec ι (Real.toNNReal ((r' : ℝ) - r)))

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

@[simp] private theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I u

private theorem measurable_phase : Measurable phase := by
  unfold phase
  fun_prop

private theorem measurable_inner_right (θ : V ι) : Measurable (fun y => inner ℝ y θ) :=
  continuous_id.inner continuous_const |>.measurable

private theorem measurable_heatReal (hf : Measurable f) (t : unitInterval) :
    Measurable (fun x => (heatDensity f t x).toReal) :=
  ENNReal.measurable_toReal.comp (measurable_heatDensity_right hf t)

/-- The conditional characteristic function is measurable in the starting point. -/
theorem measurable_incrementCharKernel (hf : IsEndpointDensity f) (r r' : unitInterval)
    (θ : EuclideanSpace ℝ ι) : Measurable (incrementCharKernel f r r' θ) := by
  let G : V ι × V ι → ℂ := fun p => (heatDensity f r' (p.1 + p.2)).toReal *
    phase (inner ℝ p.2 θ)
  have hG : Measurable G :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_heatReal hf.measurable r').comp (measurable_fst.add measurable_snd))).mul
      (measurable_phase.comp ((measurable_inner_right θ).comp measurable_snd))
  exact (Complex.continuous_ofReal.measurable.comp (measurable_heatReal hf.measurable r)).inv.mul
    hG.stronglyMeasurable.integral_prod_right'.measurable

private theorem integral_heatReal_add (hf : IsEndpointDensity f) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r ≤ r') (hr' : (r' : ℝ) < 1) (x : V ι) :
    ∫ y, (heatDensity f r' (x + y)).toReal
        ∂(gaussianVec ι (Real.toNNReal ((r' : ℝ) - r))) = (heatDensity f r x).toReal := by
  have hm : Measurable (fun y : V ι => heatDensity f r' (x + y)) :=
    (measurable_heatDensity_right hf.measurable r').comp (measurable_const_add x)
  have ht' := mem_unitInterval_Ioo_iff.2 ⟨hr.trans_le hrr', hr'⟩
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun y =>
    (heatDensity_ne_top hf ht' (x + y)).lt_top), lintegral_heatDensity_add hf.measurable hrr']

private theorem heat_mul_kernel (hf : IsEndpointDensity f) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r ≤ r') (hr' : (r' : ℝ) < 1) (θ x : V ι) :
    ((heatDensity f r x).toReal : ℂ) * incrementCharKernel f r r' θ x =
      ∫ y, ((heatDensity f r' (x + y)).toReal : ℂ) * phase (inner ℝ y θ)
        ∂(gaussianVec ι (Real.toNNReal ((r' : ℝ) - r))) := by
  have ht := mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr').trans_lt hr'⟩
  have h := toReal_heatDensity_pos hf ht x
  rw [incrementCharKernel, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne'),
    one_mul]
  unfold phase
  rfl

/-- A conditional characteristic function has modulus at most one. -/
theorem norm_incrementCharKernel_le_one (hf : IsEndpointDensity f) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r ≤ r') (hr' : (r' : ℝ) < 1) (θ x : EuclideanSpace ℝ ι) :
    ‖incrementCharKernel f r r' θ x‖ ≤ 1 := by
  have ht := mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr').trans_lt hr'⟩
  have h := toReal_heatDensity_pos hf ht x
  have hb := norm_integral_le_integral_norm (μ := gaussianVec ι (Real.toNNReal ((r' : ℝ) - r)))
    (fun y => ((heatDensity f r' (x + y)).toReal : ℂ) * phase (inner ℝ y θ))
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_phase,
    mul_one] at hb
  rw [integral_heatReal_add hf hr hrr' hr', ← heat_mul_kernel hf hr hrr' hr', norm_mul,
    Complex.norm_real, Real.norm_of_nonneg h.le] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (mul_one _).symm) h

private theorem integral_tilt_past (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    {G : WienerPath ι → ℂ} (hG : Measurable[wienerFiltration ι t] G) :
    ∫ w, G w ∂(endpointTilt ι f) =
      ∫ w, ((heatDensity f t (w t)).toReal : ℂ) * G w ∂(wienerMeasure ι) := by
  have hle := (wienerFiltration ι).le t
  have hm := measurable_heatDensity_eval hf.measurable t
  have hsm : @StronglyMeasurable _ _ _ (wienerFiltration ι t) G := hG.stronglyMeasurable
  have hsm' : @StronglyMeasurable _ _ _ (wienerFiltration ι t)
      (fun w => (heatDensity f t (w t)).toReal • G w) :=
    (ENNReal.measurable_toReal.comp hm).stronglyMeasurable.smul hsm
  rw [integral_trim (μ := endpointTilt ι f) hle hsm,
    trim_endpointTilt_eq_withDensity hf.measurable t]
  let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
  rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun w => (heatDensity_ne_top hf ht (w t)).lt_top)]
  simpa only [Complex.real_smul] using
    (integral_trim (μ := wienerMeasure ι) hle hsm').symm

/-- The kernel gives the increment characteristic function against every bounded past test. -/
theorem integral_mul_exp_increment (hf : IsEndpointDensity f) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r ≤ r') (hr' : (r' : ℝ) < 1) (θ : EuclideanSpace ℝ ι)
    {H : WienerPath ι → ℂ} (hH : Measurable[wienerFiltration ι r] H)
    (hHb : ∃ C, ∀ w, ‖H w‖ ≤ C) :
    ∫ w, H w * Complex.exp (((inner ℝ (w r' - w r) θ : ℝ) : ℂ) * Complex.I)
        ∂(endpointTilt ι f) =
      ∫ w, H w * incrementCharKernel f r r' θ (w r) ∂(endpointTilt ι f) := by
  let U := fun w : WienerPath ι => (w r, H w)
  let Y := fun w : WienerPath ι => w r' - w r
  let Φ : (V ι × ℂ) × V ι → ℂ := fun p =>
    p.1.2 * (((heatDensity f r' (p.1.1 + p.2)).toReal : ℂ) * phase (inner ℝ p.2 θ))
  have hU : Measurable[wienerFiltration ι r] U :=
    (measurable_eval_wienerFiltration le_rfl).prodMk hH
  have hY : Measurable[wienerFiltration ι r'] Y :=
    (measurable_eval_wienerFiltration le_rfl).sub (measurable_eval_wienerFiltration hrr')
  have hY' := hY.mono ((wienerFiltration ι).le r') le_rfl
  have hind : IndepFun U Y (wienerMeasure ι) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_past_wienerMeasure ι hrr') hU.comap_le
  have hΦ : Measurable Φ :=
    (measurable_snd.comp measurable_fst).mul
      ((Complex.continuous_ofReal.measurable.comp ((measurable_heatReal hf.measurable r').comp
        ((measurable_fst.comp measurable_fst).add measurable_snd))).mul
        (measurable_phase.comp ((measurable_inner_right θ).comp measurable_snd)))
  have hUU := hU.mono ((wienerFiltration ι).le r) le_rfl
  have hint : Integrable (fun w => Φ (U w, Y w)) (wienerMeasure ι) := by
    obtain ⟨C, hC⟩ := hHb
    have hm := (measurable_heatDensity_eval hf.measurable r').mono
      ((wienerFiltration ι).le r') le_rfl
    have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by
      rw [lintegral_heatDensity_eval hf.measurable, hf.lintegral_eq_one]
      exact ENNReal.one_ne_top)
    refine (hi.const_mul C).mono' (hΦ.comp (hUU.prodMk hY')).aestronglyMeasurable ?_
    exact ae_of_all _ fun w => by
      simp only [Φ, U, Y, add_sub_cancel, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_phase, mul_one]
      exact mul_le_mul_of_nonneg_right (hC w) ENNReal.toReal_nonneg
  have hfreeze := integral_pair_of_indepFun hUU hY' hind hΦ.stronglyMeasurable hint
  rw [show (wienerMeasure ι).map Y = _ from map_increment_wienerMeasure ι hrr'] at hfreeze
  have hleft : Measurable[wienerFiltration ι r'] (fun w => H w * phase (inner ℝ (Y w) θ)) :=
    (hH.mono ((wienerFiltration ι).mono hrr') le_rfl).mul
      (measurable_phase.comp ((measurable_inner_right θ).comp hY))
  have hright : Measurable[wienerFiltration ι r]
      (fun w => H w * incrementCharKernel f r r' θ (w r)) :=
    hH.mul ((measurable_incrementCharKernel hf r r' θ).comp
      (measurable_eval_wienerFiltration le_rfl))
  change ∫ w, H w * phase (inner ℝ (Y w) θ) ∂(endpointTilt ι f) = _
  have ht := mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr').trans_lt hr'⟩
  rw [integral_tilt_past hf (mem_unitInterval_Ioo_iff.2 ⟨hr.trans_le hrr', hr'⟩) hleft,
    integral_tilt_past hf ht hright]
  convert hfreeze using 1
  · apply integral_congr_ae
    exact ae_of_all _ fun w => by simp [Φ, U, Y, mul_left_comm]
  · apply integral_congr_ae
    exact ae_of_all _ fun w => by
      simp only [Φ, U, integral_const_mul, mul_left_comm _ (H w),
        heat_mul_kernel hf hr hrr' hr']

private theorem heatDensity_le_bound {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) (t : unitInterval) (x : V ι) :
    heatDensity f t x ≤ (B : ℝ≥0∞) := by
  calc
    heatDensity f t x = ∫⁻ y, f (x + y)
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
      unfold heatDensity
      rfl
    _ ≤ ∫⁻ _y, (B : ℝ≥0∞) ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) :=
      lintegral_mono fun y => hB (x + y)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

-- Apply the heat gradient formula to the later heat density at variance `r' - r`.
private theorem inner_first_moment (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r < r') (hr' : (r' : ℝ) < 1) (x θ : V ι) :
    let s := (r' : ℝ) - r
    let ht := mem_unitInterval_Ioo_iff.2
      ⟨hr, (show (r : ℝ) ≤ r' from hrr'.le).trans_lt hr'⟩
    ∫ y, (heatDensity f r' (x + y)).toReal * inner ℝ y θ
        ∂(gaussianVec ι (Real.toNNReal s)) =
      (heatDensity f r x).toReal * (s * inner ℝ (heatDrift f hf r ht x) θ) := by
  dsimp only
  let s : ℝ := (r' : ℝ) - r
  have hs : 0 < s := sub_pos.mpr hrr'
  have hs' : s < 1 := sub_lt_self _ hr |>.trans hr'
  let t : unitInterval := ⟨1 - s, ⟨sub_nonneg.mpr hs'.le, sub_le_self _ hs.le⟩⟩
  have ht0 : 0 < (t : ℝ) := sub_pos.mpr hs'
  have ht1 : (t : ℝ) < 1 := sub_lt_self _ hs
  have htvar : 1 - (t : ℝ) = s := by change 1 - (1 - s) = s; ring
  let g := heatDensity f r'
  have hg := measurable_heatDensity_right hf.measurable r'
  have hgB (z : V ι) : g z ≤ (B : ℝ≥0∞) := heatDensity_le_bound hB r' z
  have hfin : (∫⁻ z, g z ∂stdGaussian (V ι)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := B)) ?_
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := stdGaussian (V ι)) hgB)
  have heq : (fun z => (heatDensity g t z).toReal) = fun z => (heatDensity f r z).toReal := by
    funext z
    congr 1
    change (∫⁻ y, g (z + y) ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))) = _
    rw [htvar]
    exact lintegral_heatDensity_add hf.measurable hrr'.le z
  have hgrad := gradient_toReal_heatDensity hg hfin ht0 ht1 x
  rw [heq, htvar] at hgrad
  let ht : r ∈ Set.Ioo (0 : unitInterval) 1 :=
    mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr'.le).trans_lt hr'⟩
  have hmom : (∫ y, (g (x + y)).toReal • y ∂(gaussianVec ι (Real.toNNReal s))) =
      s • ((heatDensity f r x).toReal • heatDrift f hf r ht x) := by
    rw [toReal_heatDensity_smul_heatDrift hf ht,
      ← gradient_toReal_heatDensity hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)
        hr (mem_unitInterval_Ioo_iff.1 ht).2, hgrad, smul_inv_smul₀ hs.ne']
  have hi : Integrable (fun y => (g (x + y)).toReal • y)
      (gaussianVec ι (Real.toNNReal s)) := by
    refine ((integrable_norm_pow_gaussianVec (ι := ι) (Real.toNNReal s) 1).const_mul
      (B : ℝ)).mono' ((hg.comp (measurable_const_add x)).ennreal_toReal.smul
        measurable_id).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, pow_one]
    exact mul_le_mul_of_nonneg_right
      (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hgB (x + y))) (norm_nonneg _)
  have h := congrArg (innerSL ℝ θ) hmom
  rw [← (innerSL ℝ θ).integral_comp_comm hi] at h
  simpa [real_inner_comm θ, inner_smul_right, mul_left_comm] using h

private theorem gaussian_norm_moment (v : ℝ≥0) (n : ℕ) :
    ∫ y : V ι, ‖y‖ ^ n ∂(gaussianVec ι v) =
      Real.sqrt (v : ℝ) ^ n * ∫ y : V ι, ‖y‖ ^ n ∂(stdGaussian (V ι)) := by
  rw [gaussianVec_eq_map_smul, integral_map (f := fun y : V ι => ‖y‖ ^ n)
    (measurable_const_smul _).aemeasurable (continuous_norm.pow n).aestronglyMeasurable]
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]

private theorem norm_phase_sub_one_le (u : ℝ) : ‖phase u - 1‖ ≤ ‖u‖ := by
  simpa only [phase, mul_comm (u : ℂ) Complex.I] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)

private noncomputable def remainder (u : ℝ) : ℂ := phase u - 1 - (u : ℂ) * Complex.I

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem continuous_remainder : Continuous remainder :=
  (continuous_phase.sub continuous_const).sub
    (Complex.continuous_ofReal.mul continuous_const)

private theorem norm_remainder_le (u : ℝ) : ‖remainder u‖ ≤ ‖u‖ ^ 2 / 2 := by
  let a : ℂ := (u : ℂ) * Complex.I
  let F : ℝ → ℂ := fun t => remainder (t * u)
  let D : ℝ → ℂ := fun t => (phase (t * u) - 1) * a
  have hlin (t : ℝ) : HasDerivAt (fun v : ℝ => (v : ℂ) * a) a t := by
    simpa only [Complex.ofRealCLM_apply, Function.comp_apply, id_eq, Complex.ofReal_one,
      one_mul] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const a
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    convert (((hlin t).cexp.sub_const 1).sub (hlin t)) using 1
    · ext v
      simp only [F, remainder, phase, Complex.ofReal_mul, a, mul_assoc, Pi.sub_apply]
    · simp only [D, phase, Complex.ofReal_mul, a, mul_assoc, sub_mul, one_mul]
  have hDc : Continuous D :=
    ((continuous_phase.comp (continuous_id.mul continuous_const)).sub
      continuous_const).mul continuous_const
  have hFTC : ∫ t in (0 : ℝ)..1, D t = remainder u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hD t) (hDc.intervalIntegrable 0 1)]
    simp [F, remainder, phase]
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hle : (∫ t in (0 : ℝ)..1, ‖D t‖) ≤ ∫ t in (0 : ℝ)..1, ‖u‖ ^ 2 * t := by
    apply intervalIntegral.integral_mono_on zero_le_one (hDc.norm.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    intro t ht
    simp only [D, norm_mul, a, Complex.norm_real, Complex.norm_I, mul_one]
    calc
      ‖phase (t * u) - 1‖ * ‖u‖ ≤ ‖t * u‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_phase_sub_one_le _) (norm_nonneg _)
      _ = _ := by
        change _ = ‖u‖ ^ 2 * t
        rw [norm_mul, Real.norm_of_nonneg ht.1]
        ring
  refine hle.trans_eq ?_
  rw [intervalIntegral.integral_const_mul _ (fun t : ℝ => t), integral_id]
  ring

private theorem integrable_of_norm_pow {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {v : ℝ≥0}
    {g : V ι → E} (hg : Measurable g) (n : ℕ) (C : ℝ)
    (h : ∀ y, ‖g y‖ ≤ C * ‖y‖ ^ n) : Integrable g (gaussianVec ι v) :=
  ((integrable_norm_pow_gaussianVec v n).const_mul C).mono' hg.aestronglyMeasurable
    (ae_of_all _ h)

private theorem norm_remainder_inner_le (θ y : V ι) :
    ‖remainder (inner ℝ y θ)‖ ≤ (‖θ‖ ^ 2 / 2) * ‖y‖ ^ 2 := by
  calc
    _ ≤ ‖inner ℝ y θ‖ ^ 2 / 2 := norm_remainder_le _
    _ ≤ (‖y‖ * ‖θ‖) ^ 2 / 2 := by
      gcongr
      exact norm_inner_le_norm y θ
    _ = _ := by ring

private theorem norm_gaussianFactor_sub_one_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖(Real.exp (-σ) : ℂ) - 1‖ ≤ σ := by
  have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hσ)
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [Real.add_one_le_exp (-σ)]

private theorem integral_phase (v : ℝ≥0) (θ : V ι) :
    ∫ y, phase (inner ℝ y θ) ∂(gaussianVec ι v) =
      (Real.exp (-((v : ℝ) * ‖θ‖ ^ 2 / 2)) : ℂ) := by
  change charFun (gaussianVec ι v) θ = _
  rw [charFun_gaussianVec, ← Complex.ofReal_neg, Complex.ofReal_exp]

private theorem integral_inner (v : ℝ≥0) (θ : V ι) :
    ∫ y, inner ℝ y θ ∂(gaussianVec ι v) = 0 := by
  have hi : Integrable (fun y : V ι => y) (gaussianVec ι v) :=
    (memLp_id_gaussianVec v).integrable (by norm_num)
  calc
    _ = ∫ y : V ι, (innerSL ℝ θ) y ∂(gaussianVec ι v) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => real_inner_comm θ y
    _ = 0 := by rw [(innerSL ℝ θ).integral_comp_comm hi, integral_id_gaussianVec, map_zero]

private theorem integral_remainder (v : ℝ≥0) (θ : V ι) :
    ∫ y, remainder (inner ℝ y θ) ∂(gaussianVec ι v) =
      (Real.exp (-((v : ℝ) * ‖θ‖ ^ 2 / 2)) : ℂ) - 1 := by
  have hp : Integrable (fun y => phase (inner ℝ y θ)) (gaussianVec ι v) :=
    (integrable_const (1 : ℝ)).mono' (measurable_phase.comp
      (measurable_inner_right θ)).aestronglyMeasurable (ae_of_all _ fun y => (norm_phase _).le)
  have hi : Integrable (fun y => ((inner ℝ y θ : ℝ) : ℂ) * Complex.I) (gaussianVec ι v) := by
    refine integrable_of_norm_pow ((Complex.continuous_ofReal.measurable.comp
      (measurable_inner_right θ)).mul_const _) 1 ‖θ‖ (fun y => ?_)
    simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, pow_one,
      mul_comm ‖θ‖] using norm_inner_le_norm y θ
  unfold remainder
  have hsub : Integrable (fun y => phase (inner ℝ y θ) - 1) (gaussianVec ι v) :=
    hp.sub (integrable_const 1)
  rw [integral_sub hsub hi, integral_sub hp (integrable_const (1 : ℂ)), integral_phase,
    integral_mul_const, integral_complex_ofReal (μ := gaussianVec ι v)
      (f := fun y => inner ℝ y θ), integral_inner]
  simp

-- Center the exponential remainder and subtract the heat density at zero increment.
private theorem integral_heat_remainder_identity {v : ℝ≥0} (θ : V ι)
    {k : V ι → ℝ} (hk : Measurable k) {M : ℝ} (hM : ∀ y, ‖k y‖ ≤ M)
    {h b : ℝ} {K : ℂ}
    (hh : ∫ y, k y ∂(gaussianVec ι v) = h)
    (hb : ∫ y, k y * inner ℝ y θ ∂(gaussianVec ι v) = h * b)
    (hK : (h : ℂ) * K = ∫ y, (k y : ℂ) * phase (inner ℝ y θ) ∂(gaussianVec ι v)) :
    let G : ℂ := Real.exp (-((v : ℝ) * ‖θ‖ ^ 2 / 2))
    (h : ℂ) * (K - G - (b : ℂ) * Complex.I) =
      (∫ y, ((k y - k 0 : ℝ) : ℂ) * remainder (inner ℝ y θ) ∂(gaussianVec ι v)) +
        ((h - k 0 : ℝ) : ℂ) * (1 - G) := by
  dsimp only
  let P := fun y : V ι => phase (inner ℝ y θ)
  let R := fun y : V ι => remainder (inner ℝ y θ)
  let J := fun y : V ι => ((inner ℝ y θ : ℝ) : ℂ) * Complex.I
  let c := fun y : V ι => (k y : ℂ)
  have hc : Measurable c := Complex.continuous_ofReal.measurable.comp hk
  have hR : Measurable R := continuous_remainder.measurable.comp (measurable_inner_right θ)
  have hP : Integrable (fun y => c y * P y) (gaussianVec ι v) :=
    (integrable_const M).mono' (hc.mul (measurable_phase.comp
      (measurable_inner_right θ))).aestronglyMeasurable (ae_of_all _ fun y => by
        simpa only [norm_mul, Complex.norm_real, norm_phase, mul_one, c, P] using hM y)
  have hci : Integrable c (gaussianVec ι v) :=
    (integrable_const M).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [c, Complex.norm_real] using hM y)
  have hJ : Integrable (fun y => c y * J y) (gaussianVec ι v) := by
    refine integrable_of_norm_pow (hc.mul ((Complex.continuous_ofReal.measurable.comp
      (measurable_inner_right θ)).mul_const _)) 1 (M * ‖θ‖) (fun y => ?_)
    simp only [c, J, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, pow_one]
    calc
      ‖k y‖ * ‖inner ℝ y θ‖ ≤ M * (‖y‖ * ‖θ‖) :=
        mul_le_mul (hM y) (norm_inner_le_norm y θ) (norm_nonneg _) ((norm_nonneg _).trans (hM y))
      _ = _ := by ring
  have hRJ : Integrable (fun y => c 0 * R y) (gaussianVec ι v) := by
    refine integrable_of_norm_pow (hR.const_mul _) 2 (‖c 0‖ * (‖θ‖ ^ 2 / 2)) (fun y => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_remainder_inner_le θ y) (norm_nonneg _)
  have e (y : V ι) : ((k y - k 0 : ℝ) : ℂ) * R y =
      (c y * P y - c y) - c y * J y - c 0 * R y := by
    simp only [c, R, P, J, remainder, Complex.ofReal_sub]
    ring
  have hcj : ∫ y, c y * J y ∂(gaussianVec ι v) = (h : ℂ) * (b : ℂ) * Complex.I := by
    simp_rw [c, J, ← mul_assoc, ← Complex.ofReal_mul]
    rw [integral_mul_const, integral_complex_ofReal (μ := gaussianVec ι v)
      (f := fun y => k y * inner ℝ y θ), hb,
      Complex.ofReal_mul]
  have hpc : Integrable (fun y => c y * P y - c y) (gaussianVec ι v) := hP.sub hci
  have hpcj : Integrable (fun y => c y * P y - c y - c y * J y) (gaussianVec ι v) :=
    hpc.sub hJ
  rw [show (fun y : V ι => ((k y - k 0 : ℝ) : ℂ) * remainder (inner ℝ y θ)) = _ from
      funext e, integral_sub hpcj hRJ, integral_sub hpc hJ,
    integral_sub hP hci, ← hK, hcj, integral_const_mul, show (∫ y, R y ∂(gaussianVec ι v)) =
      _ from integral_remainder v θ]
  change _ = (h : ℂ) * K - (∫ y, (k y : ℂ) ∂(gaussianVec ι v)) -
    (h : ℂ) * (b : ℂ) * Complex.I - _ + _
  rw [integral_complex_ofReal (μ := gaussianVec ι v) (f := k), hh]
  simp only [c, Complex.ofReal_sub]
  ring

private noncomputable def stdMoment (ι : Type*) [Fintype ι] (n : ℕ) : ℝ :=
  ∫ y : V ι, ‖y‖ ^ n ∂(stdGaussian (V ι))

private theorem stdMoment_nonneg (n : ℕ) : 0 ≤ stdMoment ι n :=
  integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

private theorem integral_covariance_bound {v : ℝ≥0} (θ : V ι)
    {k : V ι → ℝ} (hk : Measurable k) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, ‖k y - k 0‖ ≤ L * ‖y‖) :
    let G : ℂ := Real.exp (-((v : ℝ) * ‖θ‖ ^ 2 / 2))
    ‖(∫ y, ((k y - k 0 : ℝ) : ℂ) * remainder (inner ℝ y θ) ∂(gaussianVec ι v)) +
      (((∫ y, k y ∂(gaussianVec ι v)) - k 0 : ℝ) : ℂ) * (1 - G)‖ ≤
      (L * (‖θ‖ ^ 2 / 2) * (stdMoment ι 3 + stdMoment ι 1)) *
        ((v : ℝ) * Real.sqrt (v : ℝ)) := by
  dsimp only
  let N := gaussianVec ι v
  let σ := (v : ℝ) * ‖θ‖ ^ 2 / 2
  let a := ‖θ‖ ^ 2 / 2
  let g := fun y : V ι => ((k y - k 0 : ℝ) : ℂ) * remainder (inner ℝ y θ)
  have hm1 : ∫ y : V ι, ‖y‖ ∂N = Real.sqrt (v : ℝ) * stdMoment ι 1 := by
    simpa only [pow_one, N, stdMoment] using gaussian_norm_moment (ι := ι) v 1
  have hm3 : ∫ y : V ι, ‖y‖ ^ 3 ∂N = ((v : ℝ) * Real.sqrt (v : ℝ)) * stdMoment ι 3 := by
    have hs : Real.sqrt (v : ℝ) ^ 3 = (v : ℝ) * Real.sqrt (v : ℝ) := by
      rw [pow_succ]
      exact congrArg (fun z => z * Real.sqrt (v : ℝ)) (Real.sq_sqrt (x := (v : ℝ)) v.2)
    simpa only [N, stdMoment, hs] using gaussian_norm_moment (ι := ι) v 3
  have hg : ∀ y, ‖g y‖ ≤ (L * a) * ‖y‖ ^ 3 := by
    intro y
    dsimp only [g]
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ (L * ‖y‖) * (a * ‖y‖ ^ 2) :=
        mul_le_mul (hlip y) (norm_remainder_inner_le θ y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hgmeas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp (hk.sub_const (k 0))).mul
      (continuous_remainder.measurable.comp (measurable_inner_right θ))
  have hgint : Integrable g N := integrable_of_norm_pow hgmeas 3 (L * a) hg
  have hterm : ‖∫ y, g y ∂N‖ ≤ L * a * ((v : ℝ) * Real.sqrt (v : ℝ) * stdMoment ι 3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y : V ι, (L * a) * ‖y‖ ^ 3 ∂N :=
        integral_mono hgint.norm ((integrable_norm_pow_gaussianVec v 3).const_mul _) hg
      _ = _ := by rw [integral_const_mul _ (fun y : V ι => ‖y‖ ^ 3), hm3]
  have hsub : Integrable (fun y => k y - k 0) N :=
    integrable_of_norm_pow (hk.sub_const _) 1 L (fun y => by simpa only [pow_one] using hlip y)
  have hki : Integrable k N := by
    refine (hsub.add (integrable_const (k 0))).congr ?_
    exact ae_of_all _ fun y => sub_add_cancel (k y) (k 0)
  have hmean : ‖(∫ y, k y ∂N) - k 0‖ ≤ L * (Real.sqrt (v : ℝ) * stdMoment ι 1) := by
    have he : (∫ y, k y - k 0 ∂N) = (∫ y, k y ∂N) - k 0 := by
      rw [integral_sub hki (integrable_const (k 0)), integral_const, probReal_univ,
        one_smul]
    rw [← he]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y : V ι, L * ‖y‖ ∂N := by
        apply integral_mono hsub.norm _ hlip
        simpa only [pow_one] using (integrable_norm_pow_gaussianVec v 1).const_mul L
      _ = _ := by rw [integral_const_mul _ (fun y : V ι => ‖y‖), hm1]
  have hfac : ‖1 - (Real.exp (-σ) : ℂ)‖ ≤ σ := by
    rw [norm_sub_rev]
    exact norm_gaussianFactor_sub_one_le (by dsimp [σ]; positivity)
  change ‖(∫ y, g y ∂N) + (((∫ y, k y ∂N) - k 0 : ℝ) : ℂ) *
    (1 - (Real.exp (-σ) : ℂ))‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real]
  refine (add_le_add hterm (mul_le_mul hmean hfac (norm_nonneg _) ?_)).trans_eq ?_
  · exact mul_nonneg hL (mul_nonneg (Real.sqrt_nonneg _) (stdMoment_nonneg 1))
  · dsimp only [σ, a]
    ring

-- Multiplication by the inverse phase cancels the linear term.
private theorem norm_remove_phase_le (K : ℂ) (b : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    let G : ℂ := Real.exp (-σ)
    ‖phase (-b) * K - G‖ ≤ ‖K - G - (b : ℂ) * Complex.I‖ + ‖b‖ ^ 2 / 2 + ‖b‖ * σ := by
  dsimp only
  let G : ℂ := Real.exp (-σ)
  have hinv : phase (-b) * phase b = 1 := by
    unfold phase
    rw [← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero]
  have he : phase (-b) * K - G =
      phase (-b) * (K - G - (b : ℂ) * Complex.I) - phase (-b) * remainder b +
        (phase (-b) - 1) * (G - 1) := by
    unfold remainder
    linear_combination hinv
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl) |>.trans ?_
  simp only [norm_mul, norm_phase, one_mul]
  refine add_le_add (add_le_add le_rfl (norm_remainder_le b)) ?_
  exact mul_le_mul (by simpa only [norm_neg] using norm_phase_sub_one_le (-b))
    (norm_gaussianFactor_sub_one_le hσ) (norm_nonneg _) (norm_nonneg _)

private theorem phase_cost_le (b q d s : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hb : ‖b‖ ≤ s * d * q) :
    ‖b‖ ^ 2 / 2 + ‖b‖ * (s * q ^ 2 / 2) ≤
      (q ^ 2 / 2 + q ^ 3 / 2) * (s * Real.sqrt s) * (1 + d ^ 2) := by
  have hhalf : d ≤ (1 + d ^ 2) / 2 := by nlinarith only [sq_nonneg (d - 1)]
  have hd' : d ≤ 1 + d ^ 2 :=
    hhalf.trans (div_le_self (by positivity) (by norm_num))
  have hs' : s ≤ Real.sqrt s := by
    have hroot : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs1
    calc
      s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs).symm
      _ ≤ Real.sqrt s * 1 := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  calc
    _ ≤ (s * d * q) ^ 2 / 2 + (s * d * q) * (s * q ^ 2 / 2) := by gcongr
    _ = (s * s) * ((q ^ 2 / 2) * d ^ 2 + (q ^ 3 / 2) * d) := by ring
    _ ≤ (s * Real.sqrt s) *
        ((q ^ 2 / 2) * (1 + d ^ 2) + (q ^ 3 / 2) * (1 + d ^ 2)) := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = _ := by ring

private theorem norm_increment_error_le (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {r r' : unitInterval}
    (hr : 0 < (r : ℝ)) (hrr' : r < r') (hr' : (r' : ℝ) < 1) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : V ι,
      ‖(heatDensity f r' (x + y)).toReal - (heatDensity f r' x).toReal‖ ≤ L * ‖y‖)
    (θ : V ι) (w : WienerPath ι) :
    let s := (r' : ℝ) - r
    let b := s * inner ℝ (driftProcess f hf w r) θ
    let G : ℂ := Real.exp (-(s * ‖θ‖ ^ 2 / 2))
    let A := L * (‖θ‖ ^ 2 / 2) * (stdMoment ι 3 + stdMoment ι 1)
    let D := ‖θ‖ ^ 2 / 2 + ‖θ‖ ^ 3 / 2
    ‖phase (-b) * incrementCharKernel f r r' θ (w r) - G‖ ≤
      (A * (s * Real.sqrt s)) * (heatDensity f r (w r)).toReal⁻¹ +
      (D * (s * Real.sqrt s)) * (1 + ‖driftProcess f hf w r‖ ^ 2) := by
  dsimp only
  let s : ℝ := (r' : ℝ) - r
  let β := driftProcess f hf w r
  let b := s * inner ℝ β θ
  let σ := s * ‖θ‖ ^ 2 / 2
  let v := Real.toNNReal s
  let x := w r
  let h := (heatDensity f r x).toReal
  let K := incrementCharKernel f r r' θ x
  let A := L * (‖θ‖ ^ 2 / 2) * (stdMoment ι 3 + stdMoment ι 1)
  have hs : 0 < s := sub_pos.mpr hrr'
  have hs1 : s ≤ 1 := (sub_le_self _ hr.le).trans r'.2.2
  have hv : (v : ℝ) = s := Real.coe_toNNReal _ hs.le
  have ht := mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr'.le).trans_lt hr'⟩
  have hhpos : 0 < h := toReal_heatDensity_pos hf ht x
  let k := fun y : V ι => (heatDensity f r' (x + y)).toReal
  have hk : Measurable k := (measurable_heatReal hf.measurable r').comp (measurable_const_add x)
  have hM (y : V ι) : ‖k y‖ ≤ (B : ℝ) := by
    rw [Real.norm_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ k y)]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (heatDensity_le_bound hB r' (x + y))
  have hh : ∫ y, k y ∂(gaussianVec ι v) = h := integral_heatReal_add hf hr hrr'.le hr' x
  have hb (y : V ι) : ‖k y - k 0‖ ≤ L * ‖y‖ := by
    simpa only [k, add_zero] using hlip x y
  have hmoment : ∫ y, k y * inner ℝ y θ ∂(gaussianVec ι v) = h * b := by
    have hm := inner_first_moment hf hB hr hrr' hr' x θ
    dsimp only at hm
    simpa only [b, β, driftProcess_of_mem hf w ht] using hm
  have hiden := integral_heat_remainder_identity θ hk hM hh hmoment
    (heat_mul_kernel hf hr hrr'.le hr' θ x)
  have hcov := integral_covariance_bound θ hk hL hb (v := v)
  dsimp only at hiden hcov
  rw [hh, ← hiden, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hhpos.le] at hcov
  have hlin : ‖K - (Real.exp (-σ) : ℂ) - (b : ℂ) * Complex.I‖ ≤
      (A * (s * Real.sqrt s)) * h⁻¹ := by
    calc
      _ = (h * ‖K - (Real.exp (-σ) : ℂ) - (b : ℂ) * Complex.I‖) * h⁻¹ := by
        rw [mul_comm h, mul_assoc, mul_inv_cancel₀ hhpos.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcov (inv_nonneg.mpr hhpos.le)
  have hbabs : ‖b‖ ≤ s * ‖β‖ * ‖θ‖ := by
    dsimp only [b]
    rw [norm_mul, Real.norm_of_nonneg hs.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hs.le
  change ‖phase (-b) * K - (Real.exp (-σ) : ℂ)‖ ≤ _
  have hphase := norm_remove_phase_le K b (σ := σ) (by dsimp [σ]; positivity)
  dsimp only at hphase
  rw [add_assoc] at hphase
  exact hphase.trans (add_le_add hlin (phase_cost_le b ‖θ‖ ‖β‖ s
    (norm_nonneg _) (norm_nonneg _) hs.le hs1 hbabs))

-- The reciprocal is integrable because the past marginal density cancels pointwise.
private theorem lintegral_inv_heat_real (hf : IsEndpointDensity f) {r : unitInterval}
    (hr : r ∈ Set.Ioo (0 : unitInterval) 1) :
    ∫⁻ w, ENNReal.ofReal ((heatDensity f r (w r)).toReal)⁻¹ ∂(endpointTilt ι f) = 1 := by
  have hle := (wienerFiltration ι).le r
  have hm := measurable_heatDensity_eval hf.measurable r
  have he (w : WienerPath ι) : ENNReal.ofReal ((heatDensity f r (w r)).toReal)⁻¹ =
      (heatDensity f r (w r))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (toReal_heatDensity_pos hf hr _),
      ENNReal.ofReal_toReal (heatDensity_ne_top hf hr _)]
  simp_rw [he]
  have hmInv : Measurable[wienerFiltration ι r]
      (fun w : WienerPath ι => (heatDensity f r (w r))⁻¹) := hm.inv
  rw [← lintegral_trim (μ := endpointTilt ι f) hle hmInv,
    trim_endpointTilt_eq_withDensity hf.measurable r]
  let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι r
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hmInv]
  have hp (w : WienerPath ι) : heatDensity f r (w r) * (heatDensity f r (w r))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (fun hz => (toReal_heatDensity_pos hf hr (w r)).ne' (by simp [hz]))
      (heatDensity_ne_top hf hr _)
  calc
    _ = ∫⁻ _w : WienerPath ι, (1 : ℝ≥0∞) ∂(wienerMeasure ι).trim hle :=
      lintegral_congr hp
    _ = 1 := by
      rw [lintegral_const, one_mul, trim_measurableSet_eq hle MeasurableSet.univ, measure_univ]

private theorem lintegral_one_add_drift_sq_le (hf : IsEndpointDensity f) {T : unitInterval}
    (hT : (T : ℝ) < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : unitInterval, r ≤ T →
      ∫⁻ w, ENNReal.ofReal (1 + ‖driftProcess f hf w r‖ ^ 2) ∂(endpointTilt ι f) ≤
        ENNReal.ofReal M := by
  let P := endpointTilt ι f
  let : IsProbabilityMeasure P := hf.isProbabilityMeasure_endpointTilt
  let M := ENNReal.ofReal 2 * (∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂P) +
    ENNReal.ofReal (2 * (Fintype.card ι * ((T : ℝ) / (1 - (T : ℝ)))))
  have hM : M ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_norm_sq_endpointTilt_lt_top hf).ne,
      ENNReal.ofReal_ne_top⟩
  refine ⟨1 + M.toReal, by positivity, fun r hr => ?_⟩
  have he (w : WienerPath ι) : ENNReal.ofReal (1 + ‖driftProcess f hf w r‖ ^ 2) =
      1 + ENNReal.ofReal (‖driftProcess f hf w r‖ ^ 2) := by
    rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
  change ∫⁻ w, _ ∂P ≤ _
  simp_rw [he]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hM]
  exact add_le_add le_rfl (lintegral_norm_sq_driftProcess_le_of_le hf hr hT)

private theorem heatReal_lipschitz_bound (hf : Measurable f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {T : unitInterval} (hT : (T : ℝ) < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r' : unitInterval, r' ≤ T → ∀ x y : V ι,
      ‖(heatDensity f r' (x + y)).toReal - (heatDensity f r' x).toReal‖ ≤ L * ‖y‖ := by
  obtain ⟨L, hL, hbound⟩ := exists_bound_toReal_heatDensity_derivatives hf hB hT
  refine ⟨L, hL, fun r' hr' x y => ?_⟩
  have hdiff := (contDiff_toReal_heatDensity_of_bounded hf hB
    ((show (r' : ℝ) ≤ T from hr').trans_lt hT)).differentiable (by norm_num)
  have hLip := (convex_univ : Convex ℝ (Set.univ : Set (V ι))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) (fun z _ => (hbound r' z hr').2.1)
    (Set.mem_univ x) (Set.mem_univ (x + y))
  simpa only [add_sub_cancel_left] using hLip

private theorem incrementCharKernel_same (hf : IsEndpointDensity f) {r : unitInterval}
    (hr : r ∈ Set.Ioo (0 : unitInterval) 1) (θ x : V ι) :
    incrementCharKernel f r r θ x = 1 := by
  rw [incrementCharKernel, sub_self, Real.toNNReal_zero, gaussianVec_zero, integral_dirac]
  rw [add_zero, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (toReal_heatDensity_pos hf hr x).ne')]

/-- The phase-compensated characteristic function has integrated error of order
`(r' - r) ^ (3/2)` on every preterminal interval for a bounded endpoint density. -/
theorem exists_lintegral_increment_error_le (hf : IsEndpointDensity f) {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {T : unitInterval} (hT : (T : ℝ) < 1)
    (θ : EuclideanSpace ℝ ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r r' : unitInterval, 0 < (r : ℝ) → r ≤ r' → r' ≤ T →
      ∫⁻ w, ‖Complex.exp (-((((r' : ℝ) - r) * inner ℝ (driftProcess f hf w r) θ : ℝ) : ℂ) *
              Complex.I) * incrementCharKernel f r r' θ (w r) -
            ((Real.exp (-(((r' : ℝ) - r) * ‖θ‖ ^ 2 / 2)) : ℝ) : ℂ)‖ₑ ∂(endpointTilt ι f) ≤
        ENNReal.ofReal (C * (((r' : ℝ) - r) * Real.sqrt ((r' : ℝ) - r))) := by
  obtain ⟨L, hL, hLip⟩ := heatReal_lipschitz_bound hf.measurable hB hT
  obtain ⟨M, hM, hEnergy⟩ := lintegral_one_add_drift_sq_le hf hT
  let A := L * (‖θ‖ ^ 2 / 2) * (stdMoment ι 3 + stdMoment ι 1)
  let D := ‖θ‖ ^ 2 / 2 + ‖θ‖ ^ 3 / 2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hL (by positivity))
    (add_nonneg (stdMoment_nonneg 3) (stdMoment_nonneg 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨A + D * M, add_nonneg hA (mul_nonneg hD hM), fun r r' hr hrr' hr'T => ?_⟩
  have hr' : (r' : ℝ) < 1 := (show (r' : ℝ) ≤ T from hr'T).trans_lt hT
  have ht := mem_unitInterval_Ioo_iff.2 ⟨hr, (show (r : ℝ) ≤ r' from hrr').trans_lt hr'⟩
  rcases hrr'.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul,
      zero_div, Real.exp_zero, Complex.ofReal_one, incrementCharKernel_same hf ht, sub_self,
      enorm_zero, lintegral_zero]
    exact zero_le
  let s : ℝ := (r' : ℝ) - r
  let δ := s * Real.sqrt s
  let X := fun w : WienerPath ι => ((heatDensity f r (w r)).toReal)⁻¹
  let Y := fun w : WienerPath ι => 1 + ‖driftProcess f hf w r‖ ^ 2
  let P := endpointTilt ι f
  have hδ : 0 ≤ δ := mul_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ r' from hlt.le))
    (Real.sqrt_nonneg _)
  have hX : Measurable (fun w => ENNReal.ofReal (X w)) :=
    ((measurable_heatDensity_eval hf.measurable r).mono ((wienerFiltration ι).le r)
      le_rfl).ennreal_toReal.inv.ennreal_ofReal
  have hβ : Measurable (fun w : WienerPath ι => driftProcess f hf w r) :=
    (measurable_driftProcess hf).comp (measurable_id.prodMk (measurable_const (a := r)))
  have hY : Measurable (fun w => ENNReal.ofReal (Y w)) :=
    (measurable_const.add (hβ.norm.pow_const 2)).ennreal_ofReal
  have hpoint (w : WienerPath ι) :
      ‖phase (-(s * inner ℝ (driftProcess f hf w r) θ)) * incrementCharKernel f r r' θ (w r) -
        (Real.exp (-(s * ‖θ‖ ^ 2 / 2)) : ℂ)‖ₑ ≤
        ENNReal.ofReal (A * δ) * ENNReal.ofReal (X w) +
          ENNReal.ofReal (D * δ) * ENNReal.ofReal (Y w) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hA hδ),
      ← ENNReal.ofReal_mul (mul_nonneg hD hδ),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hA hδ)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)) (mul_nonneg (mul_nonneg hD hδ)
          (add_nonneg zero_le_one (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (norm_increment_error_le hf hB hr hlt hr' hL
      (hLip r' hr'T) θ w)
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (A * δ) * ENNReal.ofReal (X w) +
        ENNReal.ofReal (D * δ) * ENNReal.ofReal (Y w) ∂P := by
      apply lintegral_mono
      intro w
      simpa only [phase, Complex.ofReal_neg] using hpoint w
    _ ≤ ENNReal.ofReal (A * δ) + ENNReal.ofReal (D * δ) * ENNReal.ofReal M := by
      rw [lintegral_add_left (hX.const_mul _), lintegral_const_mul _ hX,
        lintegral_const_mul _ hY, show (∫⁻ w, ENNReal.ofReal (X w) ∂P) = 1 from
          lintegral_inv_heat_real hf ht, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hEnergy r (hlt.le.trans hr'T)) zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hD hδ),
        ← ENNReal.ofReal_add (mul_nonneg hA hδ) (mul_nonneg (mul_nonneg hD hδ) hM)]
      congr 1
      change A * δ + D * δ * M = (A + D * M) * δ
      ring

end QD.FollmerDrift.Lit.Foellmer
