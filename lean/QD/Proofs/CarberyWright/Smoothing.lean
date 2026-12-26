module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian smoothing: small-ball probabilities from a tilted characteristic function

`P(|f| ≤ δ) ≤ e^{1/2 + |μ|δ} 𝔼 e^{-f²/(2δ²) - μ f}`, and `e^{-x²/(2δ²)}` is the Fourier transform of a Gaussian, so
`P(|f| ≤ δ) ≤ e^{1/2 + |μ|δ} (δ/√(2π)) ∫ e^{-δ²t²/2} ‖𝔼 e^{(it - μ) f}‖ dt` (Fubini).
-/

@[expose] public section

open MeasureTheory Complex Real Set

namespace QD.CarberyWright

/-- `∫ exp(-(δ²/2) t² + i x t) dt = (√(2π)/δ) e^{-x²/(2δ²)}`. -/
lemma integral_gauss_fourier {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ t : ℝ, cexp (((-(δ ^ 2 / 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 + (x * I) * t + 0) =
      ((√(2 * π) / δ : ℝ) : ℂ) * ((Real.exp (-(x ^ 2 / (2 * δ ^ 2))) : ℝ) : ℂ) := by
  have hb : (((-(δ ^ 2 / 2) : ℝ) : ℂ)).re < 0 := by
    rw [ofReal_re]; have := pow_pos hδ 2; linarith
  rw [integral_cexp_quadratic hb]
  congr 1
  · have e : (π : ℂ) / -((-(δ ^ 2 / 2) : ℝ) : ℂ) = ((2 * π / δ ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hδ.le]
  · rw [ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- **Gaussian smoothing.** For a probability measure `P`, a measurable `f` with `e^{-μ f}` integrable and `δ > 0`,
`P(|f| ≤ δ) ≤ e^{1/2 + |μ|δ} (δ/√(2π)) ∫ e^{-(δ²/2) t²} ‖𝔼 e^{(it - μ) f}‖ dt`. -/
theorem measureReal_abs_le_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (μ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω => Real.exp (-μ * f ω)) P) :
    P.real {ω | |f ω| ≤ δ} ≤ Real.exp (1 / 2 + |μ| * δ) * (δ / √(2 * π)) *
      ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * ‖∫ ω, cexp ((t * I - μ) * f ω) ∂P‖ := by
  set g : Ω → ℝ := fun ω => Real.exp (-(f ω) ^ 2 / (2 * δ ^ 2) - μ * f ω) with hg_def
  have hg_meas : Measurable g := by rw [hg_def]; fun_prop
  have hg_le : ∀ ω, g ω ≤ Real.exp (-μ * f ω) := by
    intro ω
    apply Real.exp_le_exp.2
    have : 0 ≤ (f ω) ^ 2 / (2 * δ ^ 2) := by positivity
    have e1 : -μ * f ω = -(μ * f ω) := by ring
    have e2 : -(f ω) ^ 2 / (2 * δ ^ 2) = -((f ω) ^ 2 / (2 * δ ^ 2)) := by ring
    rw [e1, e2]
    linarith
  have hg_int : Integrable g P := by
    refine hint.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hg_le ω
  set c := Real.exp (1 / 2 + |μ| * δ)
  -- the indicator bound
  have hS : MeasurableSet {ω | |f ω| ≤ δ} := measurableSet_le (by fun_prop) measurable_const
  have step1 : P.real {ω | |f ω| ≤ δ} ≤ c * ∫ ω, g ω ∂P := by
    rw [← integral_indicator_one hS, ← integral_const_mul]
    refine integral_mono ((integrable_const 1).indicator hS) (hg_int.const_mul c) fun ω => ?_
    by_cases hω : ω ∈ {ω | |f ω| ≤ δ}
    · rw [indicator_of_mem hω, Pi.one_apply]
      have hω' : |f ω| ≤ δ := hω
      have h1 : -(f ω) ^ 2 / (2 * δ ^ 2) ≥ -(1 / 2) := by
        have : (f ω) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hω' 2
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith
      have h2 : -(μ * f ω) ≥ -(|μ| * δ) := by
        have : |μ * f ω| ≤ |μ| * δ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω' (abs_nonneg _)
        have := le_abs_self (μ * f ω)
        linarith
      rw [show c * g ω = Real.exp (1 / 2 + |μ| * δ + (-(f ω) ^ 2 / (2 * δ ^ 2) - μ * f ω)) by
        rw [Real.exp_add]]
      apply Real.one_le_exp
      linarith
    · rw [indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  -- the Fourier representation
  set F : Ω → ℝ → ℂ := fun ω t => cexp (((-(δ ^ 2 / 2) : ℝ) : ℂ) * (t : ℂ) ^ 2) * cexp ((t * I - μ) * f ω)
    with hF_def
  have hFg : ∀ ω, ((g ω : ℝ) : ℂ) = ((δ / √(2 * π) : ℝ) : ℂ) * ∫ t, F ω t := by
    intro ω
    have h := integral_gauss_fourier hδ (f ω)
    have e : ∀ t : ℝ, F ω t = cexp (((-(δ ^ 2 / 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 + (f ω * I) * t + 0) *
        ((Real.exp (-μ * f ω) : ℝ) : ℂ) := by
      intro t
      simp only [hF_def]
      rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_mul_const, h, hg_def]
    have hs : 0 < √(2 * π) := by positivity
    push_cast
    have : ((δ : ℂ) / (√(2 * π) : ℂ)) * ((√(2 * π) : ℂ) / (δ : ℂ)) = 1 := by
      have h1 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
      have h2 : (√(2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
      field_simp
    rw [show ∀ X Y : ℂ, (δ : ℂ) / (√(2 * π) : ℂ) * ((√(2 * π) : ℂ) / (δ : ℂ) * X * Y) =
      ((δ : ℂ) / (√(2 * π) : ℂ) * ((√(2 * π) : ℂ) / (δ : ℂ))) * (X * Y) by intro X Y; ring, this, one_mul,
      ← Complex.exp_add]
    congr 1
    ring
  have hFnorm : ∀ ω t, ‖F ω t‖ = Real.exp (-μ * f ω) * Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by
    intro ω t
    simp only [hF_def, norm_mul, Complex.norm_exp]
    rw [mul_comm]
    congr 1
    · simp [mul_re]
    · rw [← ofReal_pow, ← ofReal_mul, ofReal_re]
  have hFint : Integrable (Function.uncurry F) (P.prod volume) := by
    have hb : 0 < δ ^ 2 / 2 := by positivity
    have hprod := hint.mul_prod (integrable_exp_neg_mul_sq hb)
    have hmeas : Measurable (Function.uncurry F) := by
      simp only [hF_def, Function.uncurry_def]
      fun_prop
    refine hprod.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [show Function.uncurry F z = F z.1 z.2 from rfl, hFnorm]
  have step2 : ∫ ω, g ω ∂P ≤ (δ / √(2 * π)) *
      ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * ‖∫ ω, cexp ((t * I - μ) * f ω) ∂P‖ := by
    have hnn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg fun ω => (Real.exp_pos _).le
    have e1 : ((∫ ω, g ω ∂P : ℝ) : ℂ) = ((δ / √(2 * π) : ℝ) : ℂ) *
        ∫ t : ℝ, cexp (((-(δ ^ 2 / 2) : ℝ) : ℂ) * (t : ℂ) ^ 2) * ∫ ω, cexp ((t * I - μ) * f ω) ∂P := by
      refine (integral_ofReal (𝕜 := ℂ) (f := g)).symm.trans ?_
      refine (integral_congr_ae (ae_of_all _ fun ω => hFg ω)).trans ?_
      rw [integral_const_mul, integral_integral_swap hFint]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hF_def]
      rw [integral_const_mul]
    have e2 := congrArg norm e1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at e2
    rw [e2]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [norm_mul, Complex.norm_exp, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  calc P.real {ω | |f ω| ≤ δ} ≤ c * ∫ ω, g ω ∂P := step1
    _ ≤ c * ((δ / √(2 * π)) *
        ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * ‖∫ ω, cexp ((t * I - μ) * f ω) ∂P‖) := by gcongr
    _ = _ := by ring

/-- The constant `∫₀^∞ u^{-1/2} e^{-u²/2} du`. -/
noncomputable def gaussHalfMoment : ℝ := ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * u ^ 2)

example : gaussHalfMoment = ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * u ^ 2) := rfl

lemma integrable_gauss_decay {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    Integrable (fun t : ℝ => Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ)) := by
  have hb : 0 < δ ^ 2 / 2 := by positivity
  refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by norm_num)
  calc Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) ≤ Real.exp (-(δ ^ 2 / 2) * t ^ 2) * 1 := by
        gcongr
    _ = _ := mul_one _

/-- `∫ e^{-(δ²/2)t²} (1 + t² s)^{-1/4} dt ≤ 2 K s^{-1/4} δ^{-1/2}`, `K = gaussHalfMoment`. -/
lemma integral_gauss_decay_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) :
    ∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) ≤
      2 * gaussHalfMoment * s ^ (-(1 / 4) : ℝ) * δ ^ (-(1 / 2) : ℝ) := by
  set h : ℝ → ℝ := fun t => Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) with hh
  have habs : (fun t => h t) = fun t => h |t| := by
    funext t
    simp only [hh, sq_abs]
  have hb : 0 < δ ^ 2 / 2 := by positivity
  rw [show (∫ t : ℝ, Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ)) = ∫ t, h t from rfl,
    habs, integral_comp_abs]
  -- the substitution `u = δ t`
  have hsub : ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(δ ^ 2 / 2) * t ^ 2) =
      δ ^ (-(1 / 2) : ℝ) * gaussHalfMoment := by
    have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => u ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * u ^ 2)) 0 hδ
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ x in Ioi (0 : ℝ), (δ * x) ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * (δ * x) ^ 2) =
        δ ^ (-(1 / 2) : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(δ ^ 2 / 2) * t ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [Real.mul_rpow hδ.le hx0]
      have : -(1 / 2) * (δ * x) ^ 2 = -(δ ^ 2 / 2) * x ^ 2 := by ring
      rw [this]
      ring
    rw [h2] at h1
    have hd : δ ^ (-(1 / 2) : ℝ) * δ ^ (-(1 / 2) : ℝ) = δ⁻¹ := by
      rw [← Real.rpow_add hδ]
      norm_num [Real.rpow_neg_one]
    have hpos : 0 < δ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hδ _
    unfold gaussHalfMoment
    apply mul_left_cancel₀ hpos.ne'
    rw [h1, ← mul_assoc, hd]
  have hint : IntegrableOn (fun t : ℝ => s ^ (-(1 / 4) : ℝ) * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(δ ^ 2 / 2) * t ^ 2)))
      (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := -(1 / 2)) (by norm_num)
    exact this.const_mul _
  have hmono : ∫ t in Ioi (0 : ℝ), h t ≤
      ∫ t in Ioi (0 : ℝ), s ^ (-(1 / 4) : ℝ) * (t ^ (-(1 / 2) : ℝ) * Real.exp (-(δ ^ 2 / 2) * t ^ 2)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => by simp only [hh]; positivity) hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    simp only [hh]
    have hq : (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) ≤ s ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) := by
      calc (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ) ≤ (t ^ 2 * s) ^ (-(1 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ = s ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ) := by
            rw [Real.mul_rpow (by positivity) hs.le, mul_comm]
            congr 1
            rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht0.le]
            norm_num
    calc Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (1 + t ^ 2 * s) ^ (-(1 / 4) : ℝ)
        ≤ Real.exp (-(δ ^ 2 / 2) * t ^ 2) * (s ^ (-(1 / 4) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = _ := by ring
  rw [integral_const_mul, hsub] at hmono
  calc 2 * ∫ t in Ioi (0 : ℝ), h t ≤ 2 * (s ^ (-(1 / 4) : ℝ) * (δ ^ (-(1 / 2) : ℝ) * gaussHalfMoment)) := by
        gcongr
    _ = _ := by ring

end QD.CarberyWright
