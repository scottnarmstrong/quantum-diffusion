module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatDensity
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The gradient of the heat density and the score bound

## Main results

All statements are about the real function `w ↦ (heatDensity f t w).toReal` and the Gaussian
`N := gaussianVec ι (1-t)` (the law of `√(1-t) G`). **The heat gradient** `∇h_t(w)` in the names and
docstrings below is Mathlib's `gradient (fun w' => (heatDensity f t w').toReal) w`; for
`0 < t < 1` and `∫⁻ f dγ < ∞` it is the integral `(1-t)⁻¹ ∫ x f(w + x) dN(x)`
(`gradient_toReal_heatDensity`). No separate `heatGradient` definition exists.

* `integrable_heatGradient_integrand`: `x ↦ f(w + x) x` is `N`-integrable.
* `hasGradientAt_toReal_heatDensity`, `gradient_toReal_heatDensity`,
  `differentiableAt_toReal_heatDensity`:
  `∇h_t(w) = (1-t)⁻¹ ∫ x f(w + x) dN(x)`, that is `(1-t)⁻¹ ∫ (z-w) f(z) p_{1-t}(z-w) dz`.
* `heatGradient_eq_stdGaussian_form`: the same as `(1-t)^{-1/2} E[f(w + √(1-t) G) G]`.
* `integrable_heatGradient_norm_sq`, `norm_sq_heatGradient_le`, `norm_sq_heatGradient_div_le`:
  **the bound (6)**, `|∇h_t(w)|² / h_t(w) ≤ (1-t)⁻² ∫ f(w + x) |x|² dN(x)`.
* `sq_norm_integral_le`: Cauchy–Schwarz for vector-valued integrals against a finite measure.

The differentiation under the
integral is carried out in the density-ratio form `P_{1-t} f(w) = ∫ f(z) ratio_w(z) dγ(z)` of
`heatDensity_eq_lintegral_density`, where the derivative of the ratio is dominated uniformly on
balls (a Gaussian times a polynomial is bounded).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift.Endpoint

variable {ι : Type*} [Fintype ι]

/-- The Gaussian density ratio
`ratioK v w z = v^{-d/2} exp(|z|²/2 - |z - w|²/(2v)) = p_v(z - w) / p_1(z)` for `0 < v` (the
formula of `map_add_gaussianVec_eq_withDensity`; private: it is only meaningful as a density ratio
for `v > 0`, and no statement outside this file mentions it). -/
private noncomputable def ratioK (v : ℝ) (w z : EuclideanSpace ℝ ι) : ℝ :=
  (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v))

/-- The density ratio is nonnegative. -/
private theorem ratioK_nonneg (v : ℝ) (w z : EuclideanSpace ℝ ι) : 0 ≤ ratioK v w z := by
  unfold ratioK; positivity

/-- The density ratio is Borel in `z`. -/
private theorem measurable_ratioK (v : ℝ) (w : EuclideanSpace ℝ ι) : Measurable (ratioK v w) := by
  unfold ratioK
  have h1 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z‖) := measurable_norm
  have h2 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z - w‖) := (measurable_id.sub_const w).norm
  exact measurable_const.mul (Real.measurable_exp.comp
    ((h1.pow_const 2 |>.div_const 2).sub ((h2.pow_const 2).div_const _)))

/-- The shifted Gaussian is `γ.withDensity (ratioK)`. -/
private theorem map_add_gaussianVec_eq_withDensity_ratioK {v : ℝ≥0} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ ι) :
    (gaussianVec ι v).map (fun z => w + z) = (stdGaussian (EuclideanSpace ℝ ι)).withDensity
      (fun z => ENNReal.ofReal (ratioK v w z)) :=
  map_add_gaussianVec_eq_withDensity v hv w

/-- Change of variables from `gaussianVec` to the standard Gaussian: for a strongly measurable `φ`,
`∫ φ(w + x) dN(0, v I)(x) = ∫ ratio(z) φ(z) dγ(z)`. -/
private theorem integral_gaussianVec_add_eq {v : ℝ≥0} (hv : v ≠ 0) (w : EuclideanSpace ℝ ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : EuclideanSpace ℝ ι → F}
    (hφ : StronglyMeasurable φ) :
    ∫ x, φ (w + x) ∂gaussianVec ι v =
      ∫ z, ratioK v w z • φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← integral_map (φ := fun z => w + z) (measurable_const_add w).aemeasurable
    hφ.aestronglyMeasurable, map_add_gaussianVec_eq_withDensity_ratioK hv w,
    integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (ratioK v w z))
      (ENNReal.measurable_ofReal.comp (measurable_ratioK v w))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, ratioK_nonneg]

/-- Completing the square in the exponent of the Gaussian density ratio:
for `v, t > 0` with `v + t = 1`,
`|z|²/2 - |z - w|²/(2v) = |w|²/(2t) - (t/(2v)) |z - w/t|²`. -/
theorem gaussianRatio_exponent_eq {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (hvt : v + t = 1)
    (z w : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v) =
      ‖w‖ ^ 2 / (2 * t) - t / (2 * v) * ‖z - t⁻¹ • w‖ ^ 2 := by
  have h1 : ‖z - t⁻¹ • w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (t⁻¹ * inner ℝ z w) + t⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
      Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  have h2 : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z w + ‖w‖ ^ 2 := norm_sub_sq_real z w
  have hv' : v = 1 - t := by linarith
  subst hv'
  rw [h1, h2]
  have ht' : t ≠ 0 := ht.ne'
  have hv'' : (1 - t) ≠ 0 := hv.ne'
  field_simp
  ring

/-- `s e^{-a s} ≤ 1/a` for `a > 0`. -/
private theorem mul_exp_neg_le {a s : ℝ} (ha : 0 < a) : s * Real.exp (-(a * s)) ≤ 1 / a := by
  have h : a * s ≤ Real.exp (a * s) := by
    have := Real.add_one_le_exp (a * s)
    linarith
  rw [le_div_iff₀ ha, Real.exp_neg]
  have hexp : 0 < Real.exp (a * s) := Real.exp_pos _
  calc s * (Real.exp (a * s))⁻¹ * a = (a * s) / Real.exp (a * s) := by field_simp
    _ ≤ 1 := by rw [div_le_one hexp]; exact h

/-- A polynomially weighted bound for the Gaussian density ratio, uniform in `z`:
`ratio(z) |z - w|² ≤ v^{-d/2} e^{|w|²/(2t)} (4v/t + 2 (1/t - 1)² |w|²)` for `v + t = 1`,
`v, t > 0`. -/
theorem gaussianRatio_mul_norm_sq_le {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (hvt : v + t = 1)
    (z w : EuclideanSpace ℝ ι) :
    (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v)) *
        ‖z - w‖ ^ 2 ≤
      (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) *
        (2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := by
  set y : EuclideanSpace ℝ ι := z - t⁻¹ • w with hy
  set a : ℝ := t / (2 * v) with ha
  have ha0 : 0 < a := by positivity
  have hzw : z - w = y + (t⁻¹ - 1) • w := by
    rw [hy, sub_smul, one_smul]
    abel
  have hnorm : ‖z - w‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := by
    have h1 : ‖z - w‖ ≤ ‖y‖ + |t⁻¹ - 1| * ‖w‖ := by
      rw [hzw]
      calc ‖y + (t⁻¹ - 1) • w‖ ≤ ‖y‖ + ‖(t⁻¹ - 1) • w‖ := norm_add_le _ _
        _ = ‖y‖ + |t⁻¹ - 1| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : (‖y‖ + |t⁻¹ - 1| * ‖w‖) ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * (|t⁻¹ - 1| * ‖w‖) ^ 2 := by
      nlinarith [sq_nonneg (‖y‖ - |t⁻¹ - 1| * ‖w‖)]
    have h3 : ‖z - w‖ ^ 2 ≤ (‖y‖ + |t⁻¹ - 1| * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (|t⁻¹ - 1| * ‖w‖) ^ 2 = (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    nlinarith
  rw [gaussianRatio_exponent_eq hv ht hvt z w]
  have hc : 0 ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι := by positivity
  have hexp : Real.exp (‖w‖ ^ 2 / (2 * t) - t / (2 * v) * ‖y‖ ^ 2) =
      Real.exp (‖w‖ ^ 2 / (2 * t)) * Real.exp (-(a * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
  rw [hexp]
  have hE1 : Real.exp (-(a * ‖y‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := mul_nonneg ha0.le (sq_nonneg ‖y‖); linarith
  have hE2 : ‖y‖ ^ 2 * Real.exp (-(a * ‖y‖ ^ 2)) ≤ 1 / a := mul_exp_neg_le ha0
  have hexpw : 0 < Real.exp (‖w‖ ^ 2 / (2 * t)) := Real.exp_pos _
  have hexpy : 0 < Real.exp (-(a * ‖y‖ ^ 2)) := Real.exp_pos _
  set P : ℝ := (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hB : 0 ≤ 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := by positivity
  have h5 : (Real.sqrt v)⁻¹ ^ Fintype.card ι *
      (Real.exp (‖w‖ ^ 2 / (2 * t)) * Real.exp (-(a * ‖y‖ ^ 2))) * ‖z - w‖ ^ 2 ≤
      P * (Real.exp (-(a * ‖y‖ ^ 2)) *
        (2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2)) := by
    rw [hP]
    have := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hc (mul_nonneg hexpw.le hexpy.le))
    calc _ ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι *
        (Real.exp (‖w‖ ^ 2 / (2 * t)) * Real.exp (-(a * ‖y‖ ^ 2))) *
          (2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := this
      _ = _ := by ring
  have h6 : Real.exp (-(a * ‖y‖ ^ 2)) * (2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) ≤
      2 * (1 / a) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := by
    have e1 : Real.exp (-(a * ‖y‖ ^ 2)) * (2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) =
        2 * (‖y‖ ^ 2 * Real.exp (-(a * ‖y‖ ^ 2))) +
          Real.exp (-(a * ‖y‖ ^ 2)) * (2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := by ring
    rw [e1]
    have e2 : Real.exp (-(a * ‖y‖ ^ 2)) * (2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) ≤
        2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := mul_le_of_le_one_left hB hE1
    linarith
  calc _ ≤ P * (Real.exp (-(a * ‖y‖ ^ 2)) *
        (2 * ‖y‖ ^ 2 + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2)) := h5
    _ ≤ P * (2 * (1 / a) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left h6 hP0
    _ = _ := by
      rw [hP, ha]; congr 2; field_simp

/-- Cauchy–Schwarz for vector-valued integrals against a finite measure. -/
theorem sq_norm_integral_le {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : Measure α} [IsFiniteMeasure m] {X : α → E}
    (hX : Integrable X m) (hX2 : Integrable (fun a => ‖X a‖ ^ 2) m) :
    ‖∫ a, X a ∂m‖ ^ 2 ≤ m.real Set.univ * ∫ a, ‖X a‖ ^ 2 ∂m := by
  set g : E := ∫ a, X a ∂m with hg
  set M : ℝ := m.real Set.univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  by_cases hMz : M = 0
  · have hm0 : m = 0 := by
      have : m Set.univ = 0 := by
        rw [hM, measureReal_def, ENNReal.toReal_eq_zero_iff] at hMz
        rcases hMz with h | h
        · exact h
        · exact absurd h (measure_ne_top _ _)
      exact Measure.measure_univ_eq_zero.1 this
    subst hm0
    simp [hg]
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
    set c : E := M⁻¹ • g with hc
    have h1 : ∀ a, ‖X a - c‖ ^ 2 = ‖X a‖ ^ 2 - 2 * inner ℝ c (X a) + ‖c‖ ^ 2 := by
      intro a
      rw [norm_sub_sq_real, real_inner_comm]
    have hi1 : Integrable (fun a => inner ℝ c (X a)) m := (hX.const_inner c)
    have hint : ∫ a, ‖X a - c‖ ^ 2 ∂m = ∫ a, ‖X a‖ ^ 2 ∂m - 2 * inner ℝ c g + ‖c‖ ^ 2 * M := by
      simp_rw [h1]
      have hA : Integrable (fun a => ‖X a‖ ^ 2 - 2 * inner ℝ c (X a)) m :=
        hX2.sub (hi1.const_mul 2)
      rw [integral_add hA (integrable_const _), integral_sub hX2 (hi1.const_mul 2),
        integral_const_mul, integral_inner hX c, integral_const]
      simp only [smul_eq_mul, ← hg, ← hM]
      ring
    have hnn : 0 ≤ ∫ a, ‖X a - c‖ ^ 2 ∂m := integral_nonneg fun a => sq_nonneg _
    rw [hint] at hnn
    have e1 : inner ℝ c g = M⁻¹ * ‖g‖ ^ 2 := by
      rw [hc, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    have e2 : ‖c‖ ^ 2 = M⁻¹ ^ 2 * ‖g‖ ^ 2 := by
      rw [hc, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hM0)]
    rw [e1, e2] at hnn
    have : ‖g‖ ^ 2 ≤ M * ∫ a, ‖X a‖ ^ 2 ∂m := by
      have h3 : M⁻¹ * ‖g‖ ^ 2 ≤ ∫ a, ‖X a‖ ^ 2 ∂m := by
        have : M⁻¹ ^ 2 * ‖g‖ ^ 2 * M = M⁻¹ * ‖g‖ ^ 2 := by field_simp
        linarith
      calc ‖g‖ ^ 2 = M * (M⁻¹ * ‖g‖ ^ 2) := by field_simp
        _ ≤ M * ∫ a, ‖X a‖ ^ 2 ∂m := mul_le_mul_of_nonneg_left h3 hM0
    exact this

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- For `t < 1` and `f ∈ L¹(γ)`, `P_{1-t} f(w)` (real part) is the Bochner integral of `f`
against the density ratio. -/
private theorem toReal_heatDensity_eq_integral (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    (heatDensity f t w).toReal =
      ∫ z, ratioK (1 - (t : ℝ)) w z * (f z).toReal ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [heatDensity_eq_lintegral_density hf h1 w]
  change (∫⁻ z, ENNReal.ofReal (ratioK (1 - (t : ℝ)) w z) * f z
    ∂(stdGaussian (EuclideanSpace ℝ ι))).toReal = _
  have hm : Measurable (fun z : EuclideanSpace ℝ ι =>
      ENNReal.ofReal (ratioK (1 - (t : ℝ)) w z) * f z) :=
    (ENNReal.measurable_ofReal.comp (measurable_ratioK _ w)).mul hf
  have hlt : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ ι)),
      ENNReal.ofReal (ratioK (1 - (t : ℝ)) w z) * f z < ∞ := by
    filter_upwards [ae_lt_top hf hfin] with z hz
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz
  rw [← integral_toReal hm.aemeasurable hlt]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ratioK_nonneg _ _ _)]

/-- The density ratio is bounded: `ratio ≤ v^{-d/2} e^{|w|²/(2t)}` (for `v, t > 0`, `v + t = 1`). -/
private theorem ratioK_le {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (hvt : v + t = 1)
    (w z : EuclideanSpace ℝ ι) :
    ratioK v w z ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) := by
  unfold ratioK
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (gaussianRatio_exponent_le hv ht hvt z w)) (by positivity)

/-- The density ratio times `|z - w|` is bounded uniformly in `z` and in `|w| ≤ r`. -/
private theorem ratioK_mul_norm_le {v t r : ℝ} (hv : 0 < v) (ht : 0 < t) (hvt : v + t = 1)
    {w : EuclideanSpace ℝ ι} (hr : ‖w‖ ≤ r) (z : EuclideanSpace ℝ ι) :
    ratioK v w z * ‖z - w‖ ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (r ^ 2 / (2 * t)) *
      (1 + 2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * r ^ 2) := by
  have h1 := ratioK_le hv ht hvt w z
  have h2 : ratioK v w z * ‖z - w‖ ^ 2 ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι *
      Real.exp (‖w‖ ^ 2 / (2 * t)) * (2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) :=
    gaussianRatio_mul_norm_sq_le hv ht hvt z w
  have hK := ratioK_nonneg v w z
  have hn : ‖z - w‖ ≤ 1 + ‖z - w‖ ^ 2 := by nlinarith [sq_nonneg (‖z - w‖ - 1 / 2)]
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hr
  have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hr 2
  have hc : 0 ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι := by positivity
  calc ratioK v w z * ‖z - w‖ ≤ ratioK v w z * (1 + ‖z - w‖ ^ 2) := mul_le_mul_of_nonneg_left hn hK
    _ = ratioK v w z + ratioK v w z * ‖z - w‖ ^ 2 := by ring
    _ ≤ (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) +
        (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) *
          (2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := add_le_add h1 h2
    _ = (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) *
          (1 + 2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) := by ring
    _ ≤ _ := by
        have : Real.exp (‖w‖ ^ 2 / (2 * t)) ≤ Real.exp (r ^ 2 / (2 * t)) :=
          Real.exp_le_exp.2 (by gcongr)
        have hpos : 0 ≤ 1 + 2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 := by positivity
        have h3 : 1 + 2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 ≤
            1 + 2 * (2 * v / t) + 2 * (t⁻¹ - 1) ^ 2 * r ^ 2 := by gcongr
        gcongr

/-- The density ratio is differentiable in the shift `w`, with derivative
`(ratio / v) ⟨z - w, ·⟩`. -/
private theorem hasFDerivAt_ratioK {v : ℝ} (z w : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun w' => ratioK v w' z) ((ratioK v w z / v) • innerSL ℝ (z - w)) w := by
  have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ ι => ‖z - w'‖ ^ 2)
      ((2 • innerSL ℝ (z - w)).comp (-(ContinuousLinearMap.id ℝ _))) w := by
    have := (hasStrictFDerivAt_norm_sq (z - w)).hasFDerivAt
    exact this.comp w ((hasFDerivAt_id w).const_sub z)
  have h2 := ((((h1.const_mul (2 * v)⁻¹).const_sub (‖z‖ ^ 2 / 2)).exp).const_mul
    ((Real.sqrt v)⁻¹ ^ Fintype.card ι))
  have hfun : (fun w' : EuclideanSpace ℝ ι => ratioK v w' z) = fun w' =>
      (Real.sqrt v)⁻¹ ^ Fintype.card ι *
        Real.exp (‖z‖ ^ 2 / 2 - (2 * v)⁻¹ * ‖z - w'‖ ^ 2) := by
    funext w'
    simp only [ratioK, div_eq_inv_mul]
  rw [hfun]
  convert h2 using 1
  ext u
  simp [ratioK, div_eq_inv_mul]
  ring

/-- Differentiation under the integral sign for the Gaussian density ratio (the domination is the
bound `ratioK_mul_norm_le`). -/
private theorem hasFDerivAt_integral_ratioK (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w₀ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun w => ∫ z, ratioK (1 - (t : ℝ)) w z * (f z).toReal
        ∂(stdGaussian (EuclideanSpace ℝ ι)))
      (∫ z, (((ratioK (1 - (t : ℝ)) w₀ z / (1 - (t : ℝ))) * (f z).toReal) •
        innerSL ℝ (z - w₀)) ∂(stdGaussian (EuclideanSpace ℝ ι))) w₀ := by
  set v : ℝ := 1 - (t : ℝ) with hv
  have hv0 : 0 < v := by rw [hv]; linarith
  have hvt : v + (t : ℝ) = 1 := by rw [hv]; ring
  set γ := stdGaussian (EuclideanSpace ℝ ι) with hγ
  have hfi : Integrable (fun z => (f z).toReal) γ :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  set r : ℝ := ‖w₀‖ + 1 with hr
  set B : ℝ := (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (r ^ 2 / (2 * (t : ℝ))) *
    (1 + 2 * (2 * v / (t : ℝ)) + 2 * ((t : ℝ)⁻¹ - 1) ^ 2 * r ^ 2) with hB
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds w₀ one_pos)
    (F := fun w z => ratioK v w z * (f z).toReal)
    (F' := fun w z => ((ratioK v w z / v) * (f z).toReal) • innerSL ℝ (z - w))
    (bound := fun z => B / v * (f z).toReal) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun w =>
      ((measurable_ratioK v w).mul hfm).aestronglyMeasurable
  · -- integrability at the base point
    have hbd : ∀ z, ‖ratioK v w₀ z * (f z).toReal‖ ≤
        (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖w₀‖ ^ 2 / (2 * (t : ℝ))) * (f z).toReal := by
      intro z
      rw [Real.norm_of_nonneg (mul_nonneg (ratioK_nonneg _ _ _) ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_right (ratioK_le hv0 h0 hvt w₀ z) ENNReal.toReal_nonneg
    exact (hfi.const_mul _).mono' ((measurable_ratioK v w₀).mul hfm).aestronglyMeasurable
      (ae_of_all _ hbd)
  · have hcont : Continuous (fun z : EuclideanSpace ℝ ι => innerSL ℝ (z - w₀)) :=
      (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
    exact ((((measurable_ratioK v w₀).div_const v).mul hfm).aestronglyMeasurable).smul
      hcont.aestronglyMeasurable
  · refine ae_of_all _ fun z x hx => ?_
    have hxn : ‖x‖ ≤ r := by
      have := Metric.mem_ball.1 hx
      rw [dist_eq_norm] at this
      calc ‖x‖ = ‖(x - w₀) + w₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ r := by rw [hr]; linarith
    have hKn := ratioK_mul_norm_le hv0 h0 hvt hxn z
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg
      (mul_nonneg (div_nonneg (ratioK_nonneg _ _ _) hv0.le) ENNReal.toReal_nonneg)]
    calc ratioK v x z / v * (f z).toReal * ‖z - x‖ =
        (ratioK v x z * ‖z - x‖) / v * (f z).toReal := by ring
      _ ≤ B / v * (f z).toReal := by
        gcongr
  · exact (hfi.const_mul _)
  · refine ae_of_all _ fun z x _ => ?_
    have := (hasFDerivAt_ratioK (v := v) z x).mul_const (f z).toReal
    convert this using 1
    rw [smul_smul, mul_comm]

/-- Change of variables from `gaussianVec` to the standard Gaussian: `x ↦ φ(w + x)` is integrable
for `gaussianVec ι v` iff `z ↦ ratio(z) φ(z)` is integrable for the standard Gaussian. -/
private theorem integrable_gaussianVec_add_iff {v : ℝ≥0} (hv : v ≠ 0) (w : EuclideanSpace ℝ ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : EuclideanSpace ℝ ι → F}
    (hφ : StronglyMeasurable φ) :
    Integrable (fun x => φ (w + x)) (gaussianVec ι v) ↔
      Integrable (fun z => ratioK v w z • φ z) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have key := integrable_withDensity_iff_integrable_smul'
    (μ := stdGaussian (EuclideanSpace ℝ ι)) (f := fun z => ENNReal.ofReal (ratioK v w z))
    (ENNReal.measurable_ofReal.comp (measurable_ratioK v w))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (g := φ)
  simp only [ENNReal.toReal_ofReal (ratioK_nonneg _ _ _)] at key
  rw [← key, ← map_add_gaussianVec_eq_withDensity_ratioK hv w,
    integrable_map_measure hφ.aestronglyMeasurable (measurable_const_add w).aemeasurable]
  rfl

/-- The integrand of the heat gradient is integrable: for `0 < t < 1` and `∫⁻ f dγ < ∞`,
`x ↦ f(w + x) x` is integrable for `N(0, (1-t) I)`, so the integral in
`gradient_toReal_heatDensity` is not Lean's default value `0` for a non-integrable integrand. -/
theorem integrable_heatGradient_integrand (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    Integrable (fun x => (f (w + x)).toReal • x)
      (gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
  have hv : Real.toNNReal (1 - (t : ℝ)) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hv0 : 0 < 1 - (t : ℝ) := by linarith
  have hvt : (1 - (t : ℝ)) + t = 1 := by ring
  have hfi : Integrable (fun z => (f z).toReal) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  have hφ : StronglyMeasurable (fun y : EuclideanSpace ℝ ι => (f y).toReal • (y - w)) :=
    (hfm.smul (measurable_id.sub_const w)).stronglyMeasurable
  have := (integrable_gaussianVec_add_iff hv w hφ).2 ?_
  · simpa using this
  · set B : ℝ := (Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * (t : ℝ))) *
      (1 + 2 * (2 * (1 - (t : ℝ)) / (t : ℝ)) + 2 * ((t : ℝ)⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) with hB
    refine (hfi.const_mul B).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((measurable_ratioK _ w).smul
        (hfm.smul (measurable_id.sub_const w))).aestronglyMeasurable
    · simp only [Real.coe_toNNReal _ hv0.le, norm_smul, Real.norm_of_nonneg (ratioK_nonneg _ _ _),
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have := ratioK_mul_norm_le hv0 h0 hvt (le_refl ‖w‖) z
      calc ratioK (1 - (t : ℝ)) w z * ((f z).toReal * ‖z - w‖) =
          (ratioK (1 - (t : ℝ)) w z * ‖z - w‖) * (f z).toReal := by ring
        _ ≤ B * (f z).toReal := mul_le_mul_of_nonneg_right this ENNReal.toReal_nonneg

/-- For `0 < t < 1` and
`∫⁻ f dγ < ∞` the real function `w ↦ P_{1-t} f(w)` has a gradient at every `w`, namely
`∇h_t(w) = (1-t)⁻¹ ∫ x f(w + x) dN(0, (1-t) I)(x)`; with `z = w + x` this is
`(1-t)⁻¹ ∫ (z - w) f(z) p_{1-t}(z - w) dz`. Proof: differentiation under the integral sign in the
density ratio form (the derivative of the ratio is dominated, uniformly on balls, by a Gaussian
times polynomial, hence by a constant). -/
theorem hasGradientAt_toReal_heatDensity (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w' => (heatDensity f t w').toReal)
      ((1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))) w := by
  have hv : Real.toNNReal (1 - (t : ℝ)) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hv0 : 0 < 1 - (t : ℝ) := by linarith
  have hvt : (1 - (t : ℝ)) + t = 1 := by ring
  have hfi : Integrable (fun z => (f z).toReal) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  have hfun : (fun w' => (heatDensity f t w').toReal) = fun w' => ∫ z,
      ratioK (1 - (t : ℝ)) w' z * (f z).toReal ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
    funext fun w' => toReal_heatDensity_eq_integral hf hfin h1 w'
  -- identify the derivative
  set G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z =>
    ((ratioK (1 - (t : ℝ)) w z / (1 - (t : ℝ))) * (f z).toReal) • (z - w) with hG
  have hGint : Integrable G (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine (hfi.const_mul ((Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι *
      Real.exp (‖w‖ ^ 2 / (2 * (t : ℝ))) *
      (1 + 2 * (2 * (1 - (t : ℝ)) / (t : ℝ)) + 2 * ((t : ℝ)⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) /
        (1 - (t : ℝ)))).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((((measurable_ratioK _ w).div_const _).mul hfm).smul
        (measurable_id.sub_const w)).aestronglyMeasurable
    · simp only [hG, norm_smul, Real.norm_of_nonneg (mul_nonneg (div_nonneg
        (ratioK_nonneg _ _ _) hv0.le) ENNReal.toReal_nonneg)]
      have := ratioK_mul_norm_le hv0 h0 hvt (le_refl ‖w‖) z
      calc ratioK (1 - (t : ℝ)) w z / (1 - (t : ℝ)) * (f z).toReal * ‖z - w‖ =
          (ratioK (1 - (t : ℝ)) w z * ‖z - w‖) / (1 - (t : ℝ)) * (f z).toReal := by ring
        _ ≤ _ := by gcongr
  have e1 : ∀ z, ((ratioK (1 - (t : ℝ)) w z / (1 - (t : ℝ))) * (f z).toReal) •
      innerSL ℝ (z - w) = innerSL ℝ (G z) := fun z => (map_smul (innerSL ℝ) _ _).symm
  have e2 : ∀ z, G z = (1 - (t : ℝ))⁻¹ • (ratioK (1 - (t : ℝ)) w z •
      ((f z).toReal • (z - w))) := by
    intro z
    simp only [hG, smul_smul, div_eq_inv_mul]
    congr 1; ring
  have hshift := integral_gaussianVec_add_eq hv w
    (φ := fun y : EuclideanSpace ℝ ι => (f y).toReal • (y - w))
    ((hfm.smul (measurable_id.sub_const w)).stronglyMeasurable)
  simp only [Real.coe_toNNReal _ hv0.le, add_sub_cancel_left] at hshift
  have hid : ∫ z, (((ratioK (1 - (t : ℝ)) w z / (1 - (t : ℝ))) * (f z).toReal) •
      innerSL ℝ (z - w)) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      innerSL ℝ ((1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))) := by
    simp_rw [e1]
    rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ) hGint]
    congr 1
    simp_rw [e2]
    rw [integral_smul, hshift]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_integral_ratioK hf hfin h0 h1 w).congr_fderiv hid

/-- **The heat gradient.** For `0 < t < 1` and `∫⁻ f dγ < ∞`, Mathlib's gradient of the real
function `w' ↦ (P_{1-t} f)(w')` at `w` is `(1-t)⁻¹ ∫ x f(w + x) dN(0, (1-t) I)(x)`. This is what
"the heat gradient `∇h_t(w)`" means in the names and docstrings of this file
(`integrable_heatGradient_integrand`, `norm_sq_heatGradient_le`, ...). -/
theorem gradient_toReal_heatDensity (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    gradient (fun w' => (heatDensity f t w').toReal) w =
      (1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) :=
  (hasGradientAt_toReal_heatDensity hf hfin h0 h1 w).gradient

/-- The weighted second moment of the heat kernel, the right side of the bound (6) on the heat
gradient, is finite: `∫ f(w + x) |x|² dN(0, (1-t) I)(x) < ∞` for `0 < t < 1` and `f ∈ L¹(γ)`. -/
theorem integrable_heatGradient_norm_sq (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    Integrable (fun x => (f (w + x)).toReal * ‖x‖ ^ 2)
      (gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
  have hv : Real.toNNReal (1 - (t : ℝ)) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hv0 : 0 < 1 - (t : ℝ) := by linarith
  have hvt : (1 - (t : ℝ)) + t = 1 := by ring
  have hfi : Integrable (fun z => (f z).toReal) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  have hφ : StronglyMeasurable (fun y : EuclideanSpace ℝ ι => (f y).toReal * ‖y - w‖ ^ 2) :=
    (hfm.mul ((measurable_id.sub_const w).norm.pow_const 2)).stronglyMeasurable
  have := (integrable_gaussianVec_add_iff hv w hφ).2 ?_
  · simpa using this
  · set B : ℝ := (Real.sqrt (1 - (t : ℝ)))⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * (t : ℝ))) *
      (2 * (2 * (1 - (t : ℝ)) / (t : ℝ)) + 2 * ((t : ℝ)⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) with hB
    refine (hfi.const_mul B).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((measurable_ratioK _ w).smul
        (hfm.mul ((measurable_id.sub_const w).norm.pow_const 2))).aestronglyMeasurable
    · simp only [Real.coe_toNNReal _ hv0.le, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (ratioK_nonneg _ _ _), Real.norm_of_nonneg ENNReal.toReal_nonneg,
        norm_pow, norm_norm]
      have := gaussianRatio_mul_norm_sq_le hv0 h0 hvt z w
      have h2 : ratioK (1 - (t : ℝ)) w z * ‖z - w‖ ^ 2 ≤ B := this
      calc ratioK (1 - (t : ℝ)) w z * ((f z).toReal * ‖z - w‖ ^ 2) =
          (ratioK (1 - (t : ℝ)) w z * ‖z - w‖ ^ 2) * (f z).toReal := by ring
        _ ≤ B * (f z).toReal := mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg

/-- **The score bound** (6) of the source (product form): for `0 < t < 1` and `f ∈ L¹(γ)`,
`|∇h_t(w)|² ≤ h_t(w) · (1-t)⁻² ∫ f(w + x) |x|² dN(0, (1-t) I)(x)`, where `∇h_t(w)` is the heat
gradient `(1-t)⁻¹ ∫ x f(w + x) dN(x) = gradient (h_t.toReal) w` (`gradient_toReal_heatDensity`);
with `z = w + x` the last factor is
`∫ f(z) |z - w|² (1-t)⁻² p_{1-t}(z - w) dz`. Proof: Cauchy–Schwarz for the finite measure
`f(w + x) dN(x)` of mass `h_t(w)` (`sq_norm_integral_le`). -/
theorem norm_sq_heatGradient_le (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    ‖(1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))‖ ^ 2 ≤
      (heatDensity f t w).toReal * ((1 - (t : ℝ))⁻¹ ^ 2 * ∫ x, (f (w + x)).toReal * ‖x‖ ^ 2
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))) := by
  set N := gaussianVec ι (Real.toNNReal (1 - (t : ℝ))) with hN
  have hfm' : Measurable (fun x : EuclideanSpace ℝ ι => f (w + x)) :=
    hf.comp (measurable_const_add w)
  have hfinN : ∫⁻ x, f (w + x) ∂N ≠ ∞ := (heatDensity_lt_top hf hfin h0 h1 w).ne
  have hlt : ∀ᵐ x ∂N, f (w + x) < ∞ := ae_lt_top hfm' hfinN
  have : IsFiniteMeasure (N.withDensity fun x => f (w + x)) := isFiniteMeasure_withDensity hfinN
  set m := N.withDensity fun x => f (w + x) with hm
  have hmreal : m.real Set.univ = (heatDensity f t w).toReal := by
    rw [measureReal_def, hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  have hX : Integrable (fun x : EuclideanSpace ℝ ι => x) m :=
    (integrable_withDensity_iff_integrable_smul' hfm' hlt).2
      (integrable_heatGradient_integrand hf hfin h0 h1 w)
  have hX2 : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) m :=
    (integrable_withDensity_iff_integrable_smul' hfm' hlt).2
      (by simpa [smul_eq_mul] using integrable_heatGradient_norm_sq hf hfin h0 h1 w)
  have key := sq_norm_integral_le hX hX2
  rw [hmreal, hm, integral_withDensity_eq_integral_toReal_smul hfm' hlt,
    integral_withDensity_eq_integral_toReal_smul hfm' hlt] at key
  simp only [smul_eq_mul] at key
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 (by linarith : 0 ≤ 1 - (t : ℝ)))]
  have hv0 : 0 < 1 - (t : ℝ) := by linarith
  calc ((1 - (t : ℝ))⁻¹) ^ 2 * ‖∫ x, (f (w + x)).toReal • x ∂N‖ ^ 2 ≤
      (1 - (t : ℝ))⁻¹ ^ 2 * ((heatDensity f t w).toReal *
        ∫ x, (f (w + x)).toReal * ‖x‖ ^ 2 ∂N) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (heatDensity f t w).toReal * ((1 - (t : ℝ))⁻¹ ^ 2 *
        ∫ x, (f (w + x)).toReal * ‖x‖ ^ 2 ∂N) := by ring


/-- **The gradient formula in standard-Gaussian form.** For every `t`,
`(1-t)⁻¹ ∫ x f(w + x) dN(0,(1-t)I)(x) = (1-t)^{-1/2} ∫ f(w + √(1-t) g) g dγ(g)` (an identity of
the two integrals). For `0 < t < 1` and `∫⁻ f dγ < ∞` both sides are `∇h_t(w)`
(`hasGradientAt_toReal_heatDensity`); at `t = 1` both sides are `0`. -/
theorem heatGradient_eq_stdGaussian_form (hf : Measurable f) (t : unitInterval)
    (w : EuclideanSpace ℝ ι) :
    (1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) =
      (Real.sqrt (1 - (t : ℝ)))⁻¹ • ∫ g, (f (w + Real.sqrt (1 - (t : ℝ)) • g)).toReal • g
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hfm : Measurable (fun z => (f z).toReal) := ENNReal.measurable_toReal.comp hf
  have hφ : StronglyMeasurable (fun x : EuclideanSpace ℝ ι => (f (w + x)).toReal • x) :=
    ((hfm.comp (measurable_const_add w)).smul measurable_id).stronglyMeasurable
  have hv : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  rw [gaussianVec_eq_map_smul, integral_map (measurable_const_smul _).aemeasurable
    hφ.aestronglyMeasurable]
  simp only [Real.coe_toNNReal _ hv]
  have e : ∀ g : EuclideanSpace ℝ ι, (f (w + Real.sqrt (1 - (t : ℝ)) • g)).toReal •
      (Real.sqrt (1 - (t : ℝ)) • g) = Real.sqrt (1 - (t : ℝ)) •
        ((f (w + Real.sqrt (1 - (t : ℝ)) • g)).toReal • g) := fun g => smul_comm _ _ _
  simp_rw [e]
  rw [integral_smul, smul_smul]
  congr 1
  rcases hv.eq_or_lt with h | h
  · rw [← h]; simp
  · have hs : 0 < Real.sqrt (1 - (t : ℝ)) := Real.sqrt_pos.2 h
    set s := Real.sqrt (1 - (t : ℝ)) with hsdef
    have h2 : s * s = 1 - (t : ℝ) := Real.mul_self_sqrt hv
    rw [← h2]
    field_simp

/-- **The score bound** (6), division form: for `0 < t < 1` and `∫⁻ f dγ < ∞`,
`|∇h_t(w)|² / h_t(w) ≤ (1-t)⁻² ∫ f(w + x) |x|² dN(0, (1-t) I)(x)`, where `∇h_t(w)` is the heat
gradient `(1-t)⁻¹ ∫ x f(w + x) dN(x) = gradient (h_t.toReal) w` (`gradient_toReal_heatDensity`).
(Both sides are real; if `h_t(w) = 0` the left side is `0`.) -/
theorem norm_sq_heatGradient_div_le (hf : Measurable f)
    (hfin : ∫⁻ z, f z ∂(stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) {t : unitInterval}
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    ‖(1 - (t : ℝ))⁻¹ • ∫ x, (f (w + x)).toReal • x
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ))))‖ ^ 2 / (heatDensity f t w).toReal ≤
      (1 - (t : ℝ))⁻¹ ^ 2 * ∫ x, (f (w + x)).toReal * ‖x‖ ^ 2
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
  have key := norm_sq_heatGradient_le hf hfin h0 h1 w
  have hnn : 0 ≤ (1 - (t : ℝ))⁻¹ ^ 2 * ∫ x, (f (w + x)).toReal * ‖x‖ ^ 2
      ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) :=
    mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg
      (sq_nonneg _))
  rcases (ENNReal.toReal_nonneg : 0 ≤ (heatDensity f t w).toReal).eq_or_lt with hz | hpos
  · rw [← hz, div_zero]; exact hnn
  · rw [div_le_iff₀ hpos]
    linarith

end QD.FollmerDrift.Endpoint
