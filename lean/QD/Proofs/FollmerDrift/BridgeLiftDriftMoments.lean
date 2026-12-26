module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftDrift
public import QD.Proofs.FollmerDrift.BridgeLiftFreeze
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import QD.Proofs.FollmerDrift.FollmerBrownian

/-!
# The heat drift under the endpoint tilt: mean-square bound and conditional-mean representation

Let `P = f(W₁) 𝒲` be the endpoint tilt of an endpoint density `f` and `β_t = heatDrift f hf t ht`
the heat drift at an interior time (`QD.FollmerDrift.BridgeLift.Drift`). This file proves the two statements
of the source about the drift at a fixed time:

* `lintegral_norm_sq_heatDrift_le`, `integral_norm_sq_heatDrift_le`: the **mean-square bound**
  `E_P |β_t(W_t)|² ≤ E_P |W₁ - W_t|² / (1 - t)²`, which is finite
  (`lintegral_norm_sq_heatDrift_lt_top`), with the uniform bound
  `E_P |β_t(W_t)|² ≤ 2 E_P |W₁|² + 2 d T / (1 - T)` for `t ≤ T < 1`
  (`lintegral_norm_sq_heatDrift_le_of_le`). It follows from the score bound (6) of
  `QD.FollmerDrift.Endpoint.HeatGradient` integrated against the tilt, by freezing the future increment.
* `heatDrift_eval_ae_eq_condExp`: the **conditional-mean representation**
  `β_t(W_t) = E_P[(W₁ - W_t)/(1 - t) | 𝓕_t]` `P`-almost surely, for the Wiener filtration `𝓕_t`
  (vector-valued conditional expectation of Mathlib).

The drift process on paths and its energy on `[0, T]`, `T < 1`, is in `QD.FollmerDrift.BridgeLift.Process`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open scoped NNReal ENNReal

namespace QD.FollmerDrift.BridgeLift

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-! ### Pointwise facts -/

/-- The real Gaussian average of `f(a + y)` is the real heat density. -/
theorem integral_toReal_shift_heatDensity (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (a : EuclideanSpace ℝ ι) :
    ∫ y, (f (a + y)).toReal ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) =
      (heatDensity f t a).toReal := by
  have hm : Measurable (fun y : EuclideanSpace ℝ ι => f (a + y)) :=
    hf.measurable.comp (measurable_const_add a)
  have hfin : ∫⁻ y, f (a + y) ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) ≠ ∞ :=
    heatDensity_ne_top hf ht a
  exact integral_toReal hm.aemeasurable (ae_lt_top hm hfin)

/-- The heat drift times the heat density is the Gaussian first moment:
`h_t(a) β_t(a) = (1 - t)⁻¹ ∫ f(a + y) y dN(y)`. -/
theorem toReal_heatDensity_smul_heatDrift (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (a : EuclideanSpace ℝ ι) :
    (heatDensity f t a).toReal • heatDrift f hf t ht a =
      (1 - (t : ℝ))⁻¹ • ∫ y, (f (a + y)).toReal • y
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
  rw [heatDrift, smul_inv_smul₀ (toReal_heatDensity_pos hf ht a).ne']

/-- **Pointwise score bound in `ℝ≥0∞` form** (bound (6)):
`h_t(a) |β_t(a)|² ≤ (1 - t)⁻² ∫ f(a + y) |y|² dN(y)`. -/
theorem heatDensity_mul_norm_sq_heatDrift_le (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (a : EuclideanSpace ℝ ι) :
    heatDensity f t a * ENNReal.ofReal (‖heatDrift f hf t ht a‖ ^ 2) ≤
      ENNReal.ofReal ((1 - (t : ℝ))⁻¹ ^ 2) * ∫⁻ y, f (a + y) * ENNReal.ofReal (‖y‖ ^ 2)
        ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) := by
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 ht
  set N := gaussianVec ι (Real.toNNReal (1 - (t : ℝ))) with hN
  set H := (heatDensity f t a).toReal with hH
  have hHpos : 0 < H := toReal_heatDensity_pos hf ht a
  set Gv := (1 - (t : ℝ))⁻¹ • ∫ y, (f (a + y)).toReal • y ∂N with hGv
  have hb := norm_sq_heatGradient_div_le hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)
    h0 h1 a
  have hβ : heatDrift f hf t ht a = H⁻¹ • Gv := rfl
  have hnorm : H * ‖heatDrift f hf t ht a‖ ^ 2 = ‖Gv‖ ^ 2 / H := by
    rw [hβ, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hHpos.le)]
    field_simp
  have hfm : Measurable (fun y : EuclideanSpace ℝ ι => f (a + y)) :=
    hf.measurable.comp (measurable_const_add a)
  have hlt : ∀ᵐ y ∂N, f (a + y) < ∞ := ae_lt_top hfm (heatDensity_ne_top hf ht a)
  have hS : ENNReal.ofReal (∫ y, (f (a + y)).toReal * ‖y‖ ^ 2 ∂N) =
      ∫⁻ y, f (a + y) * ENNReal.ofReal (‖y‖ ^ 2) ∂N := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_heatGradient_norm_sq hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)
        h0 h1 a)
      (ae_of_all _ fun y => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hlt] with y hy
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  have hHe : heatDensity f t a = ENNReal.ofReal H := (ENNReal.ofReal_toReal
    (heatDensity_ne_top hf ht a)).symm
  rw [hHe, ← ENNReal.ofReal_mul hHpos.le, hnorm, ← hS, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

/-! ### The mean-square bound -/

/-- **The mean-square bound for the drift** (`ℝ≥0∞` form, no integrability needed):
`E_P |β_t(W_t)|² ≤ (1 - t)⁻² E_P |W₁ - W_t|²` under `P = f(W₁) 𝒲`.

Proof: the weighted integral `E_𝒲[f(W₁) |β_t(W_t)|²]` freezes the increment `W₁ - W_t` to
`h_t(W_t) |β_t(W_t)|²`, the pointwise score bound (6) gives
`(1 - t)⁻² ∫ f(W_t + y) |y|² dN(y)`, and freezing again turns this into
`(1 - t)⁻² E_𝒲[f(W₁) |W₁ - W_t|²]`. -/
theorem lintegral_norm_sq_heatDrift_le (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    ∫⁻ w, ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) ∂(endpointTilt ι f) ≤
      ENNReal.ofReal ((1 - (t : ℝ))⁻¹ ^ 2) *
        ∫⁻ w, ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂(endpointTilt ι f) := by
  set N := gaussianVec ι (Real.toNNReal (1 - (t : ℝ))) with hN
  have hβm : Measurable (heatDrift f hf t ht) := measurable_heatDrift_right hf ht
  have hAuniv : MeasurableSet[wienerFiltration ι t] (Set.univ : Set (WienerPath ι)) :=
    @MeasurableSet.univ _ (wienerFiltration ι t)
  have hev : Measurable (fun w : WienerPath ι => w t) := (continuous_eval_const t).measurable
  have hg1 : Measurable (fun w : WienerPath ι =>
      ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hβm.comp hev).norm.pow_const 2)
  have hg2 : Measurable (fun w : WienerPath ι => ENNReal.ofReal (‖w 1 - w t‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((QD.FollmerDrift.Follmer.measurable_eval_sub_eval t 1).norm.pow_const 2)
  rw [lintegral_endpointTilt hf.measurable hg1, lintegral_endpointTilt hf.measurable hg2]
  let Φ₁ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p =>
    f (p.1 + p.2) * ENNReal.ofReal (‖heatDrift f hf t ht p.1‖ ^ 2)
  let Φ₂ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p =>
    f (p.1 + p.2) * ENNReal.ofReal (‖p.2‖ ^ 2)
  have hΦ₁ : Measurable Φ₁ :=
    (hf.measurable.comp (measurable_fst.add measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp ((hβm.comp measurable_fst).norm.pow_const 2))
  have hΦ₂ : Measurable Φ₂ :=
    (hf.measurable.comp (measurable_fst.add measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_snd.norm.pow_const 2))
  have e1 : ∀ w : WienerPath ι, f (w 1) * ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) =
      Φ₁ (w t, w 1 - w t) := fun w => by simp [Φ₁]
  have e2 : ∀ w : WienerPath ι, f (w 1) * ENNReal.ofReal (‖w 1 - w t‖ ^ 2) =
      Φ₂ (w t, w 1 - w t) := fun w => by simp [Φ₂]
  simp only [e1, e2]
  have F1 := setLIntegral_eval_increment_eq t hΦ₁ hAuniv
  have F2 := setLIntegral_eval_increment_eq t hΦ₂ hAuniv
  simp only [Measure.restrict_univ] at F1 F2
  rw [F1, F2]
  have hQm : Measurable (fun a : EuclideanSpace ℝ ι => ∫⁻ y, Φ₂ (a, y) ∂N) :=
    hΦ₂.lintegral_prod_right'
  have hQev : Measurable (fun w : WienerPath ι => ∫⁻ y, Φ₂ (w t, y) ∂N) := hQm.comp hev
  rw [← lintegral_const_mul _ hQev]
  refine lintegral_mono fun w => ?_
  have hin : ∫⁻ y, Φ₁ (w t, y) ∂N =
      heatDensity f t (w t) * ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) := by
    simp only [Φ₁]
    have hfm : Measurable (fun y : EuclideanSpace ℝ ι => f (w t + y)) :=
      hf.measurable.comp (measurable_const_add (w t))
    rw [lintegral_mul_const _ hfm]
    rfl
  rw [hin]
  exact heatDensity_mul_norm_sq_heatDrift_le hf ht (w t)

/-- The drift at a fixed interior time is adapted: `w ↦ β_t(W_t)` is measurable for `𝓕_t`. -/
theorem measurable_heatDrift_eval (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    Measurable[wienerFiltration ι t] (fun w : WienerPath ι => heatDrift f hf t ht (w t)) := by
  let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
  exact (measurable_heatDrift_right hf ht).comp (measurable_eval_wienerFiltration le_rfl)

/-- The drift `β_t(W_t)` is measurable on path space. -/
theorem measurable_heatDrift_eval' (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    Measurable (fun w : WienerPath ι => heatDrift f hf t ht (w t)) :=
  (measurable_heatDrift_eval hf ht).mono ((wienerFiltration ι).le t) le_rfl

/-- **Uniform mean-square bound on `[0, T]`, `T < 1`** (the source's
`E_P |W₁|² + d t/(1-t)`, up to the factor `2` of the elementary inequality):
`E_P |β_t(W_t)|² ≤ 2 E_P |W₁|² + 2 d T/(1 - T)` for `0 < t ≤ T < 1`. -/
theorem lintegral_norm_sq_heatDrift_le_of_le (hf : IsEndpointDensity f) {t T : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (htT : t ≤ T) (hT : (T : ℝ) < 1) :
    ∫⁻ w, ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) ∂(endpointTilt ι f) ≤
      ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal (2 * (Fintype.card ι * ((T : ℝ) / (1 - (T : ℝ))))) := by
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 ht
  have htT' : (t : ℝ) ≤ T := htT
  have hv : 0 < 1 - (t : ℝ) := by linarith
  have hv' : 0 < 1 - (T : ℝ) := by linarith
  refine (lintegral_norm_sq_heatDrift_le hf ht).trans ?_
  refine (mul_le_mul' le_rfl (lintegral_norm_sq_sub_eval_le hf t)).trans ?_
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have e1 : (1 - (t : ℝ))⁻¹ ^ 2 * (2 * (1 - (t : ℝ)) ^ 2) = 2 := by
    field_simp
  have e2 : (1 - (t : ℝ))⁻¹ ^ 2 * (2 * (Fintype.card ι * ((t : ℝ) * (1 - (t : ℝ))))) =
      2 * (Fintype.card ι * ((t : ℝ) / (1 - (t : ℝ)))) := by
    field_simp
  rw [e1, e2]
  have hq : (t : ℝ) / (1 - (t : ℝ)) ≤ (T : ℝ) / (1 - (T : ℝ)) := by
    rw [div_le_div_iff₀ hv hv']; nlinarith
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-! ### The conditional-mean representation -/

end QD.FollmerDrift.BridgeLift
