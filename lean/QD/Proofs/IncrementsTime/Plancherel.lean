module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Lemma 20.4: Plancherel in time

A nonnegative smooth `f` of integral one, supported so close to zero that `|f̂| ≥ 1/2` on
`[-1,1]`, the representation of `f(T'(s - λ))` as a superposition of the characters `e^{-ivs}`, and the resulting bound of a
time average over `[-T', T']` by the integral over the centres `λ`.
-/

@[expose] public section

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ENNReal Real

namespace QD.IncrementsTime

/-- Plancherel for a function which is integrable and square integrable. -/
lemma lintegral_sq_fourier (φ : ℝ → ℂ) (h1 : Integrable φ) (h2 : MemLp φ 2) :
    ∫⁻ ξ, ‖𝓕 φ ξ‖ₑ ^ 2 = ∫⁻ v, ‖φ v‖ₑ ^ 2 := by
  set f2 : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp φ with hf2
  set g : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f2 with hg
  have hcont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  have hae : ∀ᵐ x : ℝ, (g : ℝ → ℂ) x = 𝓕 φ x := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by norm_num))
      hcont.locallyIntegrable fun ρ hρ hρc => ?_
    have hρs : ContDiff ℝ ∞ fun x => (ρ x : ℂ) := Complex.ofRealCLM.contDiff.comp hρ
    have hρk : HasCompactSupport fun x => (ρ x : ℂ) := hρc.comp_left Complex.ofReal_zero
    set ψ : SchwartzMap ℝ ℂ := hρk.toSchwartzMap hρs with hψ
    have h3 := congrArg (fun u : TemperedDistribution ℝ ℂ => u ψ) (Lp.fourier_toTemperedDistribution_eq f2)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h3
    have h4 : ∫ x, (𝓕 ψ : SchwartzMap ℝ ℂ) x • (f2 : ℝ → ℂ) x = ∫ x, (𝓕 ψ : SchwartzMap ℝ ℂ) x • φ x := by
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hf2, hx]
    have h5 : ∫ x, (𝓕 ψ : SchwartzMap ℝ ℂ) x • φ x = ∫ x, ψ x • 𝓕 φ x := by
      have k := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ)
        (f := ⇑ψ) (g := φ) Real.continuous_fourierChar continuous_inner ψ.integrable h1
      rw [flip_innerₗ] at k
      rw [SchwartzMap.fourier_coe]
      exact k
    rw [h4, h5] at h3
    have e : ∀ x, ψ x = (ρ x : ℂ) := fun x => rfl
    simp only [e, smul_eq_mul] at h3
    simp only [Complex.real_smul]
    exact h3.symm
  have hn : ‖g‖ = ‖f2‖ := Lp.norm_fourier_eq f2
  have hn' : eLpNorm (g : ℝ → ℂ) 2 volume = eLpNorm (f2 : ℝ → ℂ) 2 volume := by
    rw [Lp.norm_def, Lp.norm_def] at hn
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top g) (Lp.eLpNorm_ne_top f2)).1 hn
  have h6 : eLpNorm (𝓕 φ) 2 volume = eLpNorm φ 2 volume :=
    (eLpNorm_congr_ae (hae.mono fun x hx => hx.symm)).trans (hn'.trans (eLpNorm_congr_ae h2.coeFn_toLp))
  have key : ∀ u : ℝ → ℂ, AEStronglyMeasurable u volume → ∫⁻ x, ‖u x‖ₑ ^ 2 = (eLpNorm u 2 volume) ^ 2 := by
    intro u hu
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [key _ hcont.aestronglyMeasurable, key _ h1.aestronglyMeasurable, h6]

/-! ### The time window -/

/-- The bump of radius one half. -/
noncomputable def timeBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The nonnegative smooth function of integral one. -/
noncomputable def tf (θ : ℝ) : ℝ :=
  timeBump.normed volume θ

lemma contDiff_tf : ContDiff ℝ ∞ tf :=
  timeBump.contDiff_normed

lemma hasCompactSupport_tf : HasCompactSupport tf :=
  timeBump.hasCompactSupport_normed

lemma tsupport_tf : tsupport tf = Metric.closedBall 0 (1 / 2) :=
  timeBump.tsupport_normed_eq

lemma tf_nonneg (θ : ℝ) : 0 ≤ tf θ :=
  timeBump.nonneg_normed θ

lemma integral_tf : ∫ θ, tf θ = 1 :=
  timeBump.integral_normed

lemma abs_le_of_tf_ne_zero {θ : ℝ} (h : tf θ ≠ 0) : |θ| ≤ 1 / 2 := by
  have k : θ ∈ tsupport tf := subset_tsupport _ h
  rwa [tsupport_tf, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at k

lemma compact_tfC : HasCompactSupport fun θ => (tf θ : ℂ) :=
  hasCompactSupport_tf.comp_left Complex.ofReal_zero

lemma smooth_tfC : ContDiff ℝ ∞ fun θ => (tf θ : ℂ) :=
  Complex.ofRealCLM.contDiff.comp contDiff_tf

/-- `tf` as a Schwartz function. -/
noncomputable def tfS : SchwartzMap ℝ ℂ :=
  compact_tfC.toSchwartzMap smooth_tfC

lemma half_le_norm_fourier_tf {η : ℝ} (hη : |2 * π * η| ≤ 1) : 1 / 2 ≤ ‖(𝓕 tfS : SchwartzMap ℝ ℂ) η‖ := by
  have hint : Integrable fun θ : ℝ => (Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ) := by
    have c : Continuous fun θ : ℝ => (Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).mul
        (Complex.continuous_ofReal.comp contDiff_tf.continuous)
    exact c.integrable_of_hasCompactSupport compact_tfC.mul_left
  have e : (𝓕 tfS : SchwartzMap ℝ ℂ) η = ∫ θ : ℝ, (Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    rfl
  have hre : ∀ θ, tf θ * (1 / 2) ≤ ((Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ)).re := by
    intro θ
    rcases eq_or_ne (tf θ) 0 with h0 | h0
    · simp [h0]
    have hθ := abs_le_of_tf_ne_zero h0
    have h1 : ((Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ)).re = Real.cos (2 * π * (-(θ * η))) * tf θ := by
      rw [Complex.re_mul_ofReal, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re]
    have h2 : |2 * π * (-(θ * η))| ≤ 1 / 2 := by
      have e2 : 2 * π * (-(θ * η)) = -(θ * (2 * π * η)) := by ring
      rw [e2, abs_neg, abs_mul]
      exact (mul_le_mul hθ hη (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have h3 : 1 / 2 ≤ Real.cos (2 * π * (-(θ * η))) := by
      have k := Real.one_sub_sq_div_two_le_cos (x := 2 * π * (-(θ * η)))
      have k2 : (2 * π * (-(θ * η))) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith only [k, k2]
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (tf_nonneg θ)
  have h4 : 1 / 2 ≤ ((𝓕 tfS : SchwartzMap ℝ ℂ) η).re := by
    rw [e]
    have k : ∫ θ : ℝ, ((Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ)).re =
        (∫ θ : ℝ, (Real.fourierChar (-(θ * η)) : ℂ) * (tf θ : ℂ)).re := integral_re hint
    rw [← k]
    refine le_trans (le_of_eq ?_) (integral_mono
      ((contDiff_tf.continuous.integrable_of_hasCompactSupport hasCompactSupport_tf).mul_const (1 / 2)) hint.re hre)
    rw [integral_mul_const, integral_tf, one_mul]
  exact h4.trans (Complex.re_le_norm _)

/-- The weight `w(v) = (2πT')⁻¹ f̂(-v/T')` of the superposition. -/
noncomputable def wfun (T' v : ℝ) : ℂ :=
  (2 * π * T')⁻¹ • (𝓕 tfS : SchwartzMap ℝ ℂ) (-(2 * π * T')⁻¹ * v)

lemma continuous_wfun (T' : ℝ) : Continuous (wfun T') :=
  ((𝓕 tfS : SchwartzMap ℝ ℂ).continuous.comp (continuous_const.mul continuous_id)).const_smul ((2 * π * T')⁻¹ : ℝ)

lemma integrable_wfun {T' : ℝ} (hT : 0 < T') : Integrable (wfun T') := by
  have h : (2 * π * T')⁻¹ ≠ 0 := (inv_pos.2 (by positivity)).ne'
  exact (((𝓕 tfS : SchwartzMap ℝ ℂ).integrable (μ := volume)).comp_mul_left' (neg_ne_zero.2 h)).smul
    ((2 * π * T')⁻¹ : ℝ)

lemma norm_wfun_le {T' : ℝ} (hT : 0 < T') : ∃ B : ℝ, ∀ v, ‖wfun T' v‖ ≤ B := by
  refine ⟨(2 * π * T')⁻¹ * SchwartzMap.seminorm ℝ 0 0 (𝓕 tfS : SchwartzMap ℝ ℂ), fun v => ?_⟩
  have h : 0 ≤ (2 * π * T')⁻¹ := inv_nonneg.2 (by positivity)
  rw [wfun, norm_smul, Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ _ _) h

/-- `f(T'(s - λ))` is the superposition of the characters `e^{-ivs}` with the weight `e^{ivλ} w(v)`. -/
lemma tf_eq_integral {T' : ℝ} (hT : 0 < T') (l s : ℝ) :
    (tf (T' * (s - l)) : ℂ) =
      ∫ v : ℝ, (Complex.exp (Complex.I * v * l) * wfun T' v) * Complex.exp (-(Complex.I * v * s)) := by
  set G : SchwartzMap ℝ ℂ := 𝓕 tfS with hG
  set a : ℝ := -(2 * π * T')⁻¹ with ha
  have hpos : 0 < 2 * π * T' := by positivity
  set F : ℝ → ℂ := fun ξ => (Real.fourierChar (ξ * (T' * (s - l))) : ℂ) * G ξ with hF
  have h1 : (tf (T' * (s - l)) : ℂ) = ∫ ξ, F ξ := by
    have h0 : FourierTransformInv.fourierInv (𝓕 tfS : SchwartzMap ℝ ℂ) = tfS := FourierTransform.fourierInv_fourier_eq tfS
    have h := congrArg (fun u : SchwartzMap ℝ ℂ => u (T' * (s - l))) h0
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    change (tfS (T' * (s - l)) : ℂ) = _
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    change Real.fourierChar (inner ℝ ξ (T' * (s - l))) • G ξ = F ξ
    rw [Circle.smul_def, smul_eq_mul, hF]
    have e : inner ℝ ξ (T' * (s - l)) = ξ * (T' * (s - l)) := by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [e]
  have h2 : ∫ v, F (a * v) = |a⁻¹| • ∫ ξ, F ξ := Measure.integral_comp_mul_left F a
  have h3 : |a⁻¹| = 2 * π * T' := by
    rw [ha, inv_neg, inv_inv, abs_neg, abs_of_pos hpos]
  have h4 : ∫ ξ, F ξ = ∫ v, (2 * π * T')⁻¹ • F (a * v) := by
    rw [integral_smul, h2, h3, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [h1, h4]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hchar : (Real.fourierChar (a * v * (T' * (s - l))) : ℂ) =
      Complex.exp (Complex.I * v * l) * Complex.exp (-(Complex.I * v * s)) := by
    rw [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    have e : 2 * π * (a * v * (T' * (s - l))) = -(v * (s - l)) := by
      rw [ha]
      field_simp
    rw [e]
    push_cast
    ring
  simp only [hF, wfun, ← hG, ← ha, hchar, Complex.real_smul]
  ring

/-- **Plancherel in time**: if `G(λ) = ∫ e^{ivλ} w(v) u(v) dv`, the integral of `|u|²` over `[-T', T']` is at most
`8π T'²` times the integral of `|G|²` over the centres. -/
lemma window_bound {T' : ℝ} (hT : 0 < T') {u : ℝ → ℂ} (hu : Continuous u) {B : ℝ} (hB : ∀ v, ‖u v‖ ≤ B) :
    ∫⁻ v in Set.Icc (-T') T', ‖u v‖ₑ ^ 2 ≤ ENNReal.ofReal (8 * π * T' ^ 2) *
      ∫⁻ l : ℝ, ‖∫ v : ℝ, (Complex.exp (Complex.I * v * l) * wfun T' v) * u v‖ₑ ^ 2 := by
  set φ : ℝ → ℂ := fun v => wfun T' v * u v with hφ
  have h1 : Integrable φ := (integrable_wfun hT).mul_bdd hu.aestronglyMeasurable (ae_of_all _ hB)
  have h2 : MemLp φ 2 := by
    obtain ⟨Bw, hBw⟩ := norm_wfun_le hT
    have hφc : Continuous φ := (continuous_wfun T').mul hu
    have htop : MemLp φ ∞ := memLp_top_of_bound hφc.aestronglyMeasurable (Bw * B)
      (ae_of_all _ fun v => by
        rw [hφ, norm_mul]
        exact mul_le_mul (hBw v) (hB v) (norm_nonneg _) ((norm_nonneg _).trans (hBw v)))
    refine (memLp_two_iff_integrable_sq_norm hφc.aestronglyMeasurable).2 ?_
    have k : Integrable fun v => ‖φ v‖ * ‖φ v‖ :=
      h1.norm.mul_bdd (c := Bw * B) hφc.norm.aestronglyMeasurable (ae_of_all _ fun v => by
        rw [norm_norm, hφ, norm_mul]
        exact mul_le_mul (hBw v) (hB v) (norm_nonneg _) ((norm_nonneg _).trans (hBw v)))
    simpa only [sq] using k
  set G : ℝ → ℂ := fun l => ∫ v : ℝ, (Complex.exp (Complex.I * v * l) * wfun T' v) * u v with hG
  set a : ℝ := -(2 * π)⁻¹ with ha
  have ha0 : a ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by positivity))
  have hGF : ∀ l, G l = 𝓕 φ (a * l) := by
    intro l
    rw [hG, Real.fourier_real_eq]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change _ = Real.fourierChar (-(v * (a * l))) • φ v
    have e : 2 * π * -(v * (a * l)) = v * l := by
      rw [ha]
      field_simp
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, e]
    simp only [hφ]
    push_cast
    ring_nf
  have hPl : ∫⁻ l, ‖G l‖ₑ ^ 2 = ENNReal.ofReal (2 * π) * ∫⁻ v, ‖φ v‖ₑ ^ 2 := by
    have hm : Measurable fun ξ => ‖𝓕 φ ξ‖ₑ ^ 2 :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        h1).measurable.enorm.pow_const 2
    have k := lintegral_map (μ := volume) hm (measurable_const_mul a)
    rw [Real.map_volume_mul_left ha0, lintegral_smul_measure, smul_eq_mul] at k
    have e : |a⁻¹| = 2 * π := by
      rw [ha, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
    rw [e, lintegral_sq_fourier φ h1 h2] at k
    simp only [hGF]
    exact k.symm
  have hlow : ∀ v ∈ Set.Icc (-T') T', ‖u v‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 * π * T') ^ 2) * ‖φ v‖ₑ ^ 2 := by
    intro v hv
    have hpos : 0 < 2 * π * T' := by positivity
    have hw : 1 ≤ 4 * π * T' * ‖wfun T' v‖ := by
      have k : 1 / 2 ≤ ‖(𝓕 tfS : SchwartzMap ℝ ℂ) (-(2 * π * T')⁻¹ * v)‖ := by
        refine half_le_norm_fourier_tf ?_
        have e : 2 * π * (-(2 * π * T')⁻¹ * v) = -(v / T') := by field_simp
        rw [e, abs_neg, abs_div, abs_of_pos hT, div_le_one hT]
        exact abs_le.2 hv
      rw [wfun, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
      have e : 4 * π * T' * ((2 * π * T')⁻¹ * ‖(𝓕 tfS : SchwartzMap ℝ ℂ) (-(2 * π * T')⁻¹ * v)‖) =
          2 * ‖(𝓕 tfS : SchwartzMap ℝ ℂ) (-(2 * π * T')⁻¹ * v)‖ := by
        field_simp
        ring
      rw [e]
      linarith only [k]
    have hle : ‖u v‖ ≤ 4 * π * T' * ‖φ v‖ := by
      have k := mul_le_mul_of_nonneg_right hw (norm_nonneg (u v))
      rw [one_mul] at k
      rw [hφ, norm_mul]
      exact k.trans_eq (by ring)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  calc ∫⁻ v in Set.Icc (-T') T', ‖u v‖ₑ ^ 2
      ≤ ∫⁻ v in Set.Icc (-T') T', ENNReal.ofReal ((4 * π * T') ^ 2) * ‖φ v‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_Icc hlow
    _ ≤ ∫⁻ v, ENNReal.ofReal ((4 * π * T') ^ 2) * ‖φ v‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((4 * π * T') ^ 2) * ∫⁻ v, ‖φ v‖ₑ ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (8 * π * T' ^ 2) * ∫⁻ l, ‖G l‖ₑ ^ 2 := by
        rw [hPl, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end QD.IncrementsTime
