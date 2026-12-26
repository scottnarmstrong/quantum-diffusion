module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointHeatGradient
import QD.Proofs.FollmerDrift.FollmerBrownian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Freezing the future increment, and second moments under the endpoint tilt

Shared tools of the drift, lift and quotient modules of `QD.FollmerDrift.BridgeLift`. On canonical Wiener
space `WienerPath ι` with `𝒲 = wienerMeasure ι`
and the Wiener filtration `𝓕_t`, the increment `W₁ - W_t` is independent of `𝓕_t` with law
`N(0, (1 - t) I)`. Hence, for a function `Φ(a, y)` the conditional expectation of
`Φ(W_t, W₁ - W_t)` given `𝓕_t` is the Gaussian average `∫ Φ(W_t, y) dN(y)`.

## Main statements

* `integral_pair_of_indepFun`: the Bochner freezing lemma for independent `U, Y` (the
  `QD.FollmerDrift.Endpoint.lintegral_pair_of_indepFun` analogue for integrable vector-valued integrands).
* `setIntegral_freeze`: for `A ∈ 𝓕_t`,
  `∫_A Φ(W_t, W₁ - W_t) d𝒲 = ∫_A (∫ Φ(W_t, y) dN(y)) d𝒲` for integrable `Φ(W_t, W₁ - W_t)`
  (Bochner form; the `ℝ≥0∞` form for every Borel `Φ` is
  `QD.FollmerDrift.Endpoint.setLIntegral_eval_increment_eq`).
* `setIntegral_endpointTilt`, `lintegral_endpointTilt`: integrals against the tilt
  `P = f(W₁) 𝒲` are integrals against `𝒲` weighted by `f(W₁)`.
* `integral_norm_sq_eval_bridgeLaw`: `E ‖b_t‖² = d · t (1 - t)` for the Brownian bridge.
* `lintegral_norm_sq_sub_eval_le`: **second moment of the future increment under the tilt**,
  `E_P ‖W₁ - W_t‖² ≤ 2 (1 - t)² E_P ‖W₁‖² + 2 d t (1 - t)`, which is finite by the finite entropy
  bound `E_P ‖W₁‖² < ∞` of `QD.FollmerDrift.Endpoint.Tilt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open scoped NNReal ENNReal

namespace QD.FollmerDrift.BridgeLift

variable {ι : Type*} [Fintype ι]

/-! ### The freezing lemma -/

section Freezing

/-- **Freezing lemma, Bochner form.** If `U` and `Y` are independent under a probability measure
`μ` and `Φ(U, Y)` is integrable, then
`∫ Φ(U, Y) dμ = ∫ (∫ Φ(U(ω), y) d(μ ∘ Y⁻¹)(y)) dμ(ω)`. -/
theorem integral_pair_of_indepFun {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → S} {Y : Ω → T}
    (hU : Measurable U) (hY : Measurable Y) (h : IndepFun U Y μ) {Φ : S × T → E'}
    (hΦ : StronglyMeasurable Φ) (hint : Integrable (fun ω => Φ (U ω, Y ω)) μ) :
    ∫ ω, Φ (U ω, Y ω) ∂μ = ∫ ω, ∫ y, Φ (U ω, y) ∂(μ.map Y) ∂μ := by
  have h1 : μ.map (fun ω => (U ω, Y ω)) = (μ.map U).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hY.aemeasurable).1 h
  have hUY : Measurable (fun ω => (U ω, Y ω)) := hU.prodMk hY
  have hint' : Integrable Φ ((μ.map U).prod (μ.map Y)) := by
    rw [← h1]
    exact (integrable_map_measure hΦ.aestronglyMeasurable hUY.aemeasurable).2 hint
  calc ∫ ω, Φ (U ω, Y ω) ∂μ = ∫ p, Φ p ∂(μ.map (fun ω => (U ω, Y ω))) :=
        (integral_map hUY.aemeasurable hΦ.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((μ.map U).prod (μ.map Y)) := by rw [h1]
    _ = ∫ s, ∫ y, Φ (s, y) ∂(μ.map Y) ∂(μ.map U) := integral_prod _ hint'
    _ = ∫ ω, ∫ y, Φ (U ω, y) ∂(μ.map Y) ∂μ :=
        integral_map hU.aemeasurable hΦ.integral_prod_right'.aestronglyMeasurable

end Freezing

/-! ### Integrals against the tilt -/

section Tilt

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The `ℝ≥0∞`-valued integral against the tilt is the `f(W₁)`-weighted integral against `𝒲`. -/
theorem lintegral_endpointTilt (hf : Measurable f) {g : WienerPath ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g w ∂(endpointTilt ι f) = ∫⁻ w, f (w 1) * g w ∂(wienerMeasure ι) :=
  lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_eval_one) hg

end Tilt

/-! ### Second moments -/

section SecondMoment

/-- **The second moment of the Brownian bridge:** `E ‖b_t‖² = d · t (1 - t)`. -/
theorem integral_norm_sq_eval_bridgeLaw (t : unitInterval) :
    ∫ b, ‖b t‖ ^ 2 ∂(bridgeLaw ι) = Fintype.card ι * ((t : ℝ) * (1 - (t : ℝ))) := by
  classical
  have hmem : ∀ i, MemLp (fun b : WienerPath ι => b t i) 2 (bridgeLaw ι) := fun i =>
    ((isGaussianProcess_bridgeLaw ι).hasGaussianLaw_eval (i, t)).memLp_two
  have h1 : ∀ i, ∫ b, (b t i) ^ 2 ∂(bridgeLaw ι) = (t : ℝ) * (1 - (t : ℝ)) := by
    intro i
    have hc := covariance_eval_bridgeLaw ι i i t t
    rw [covariance_self (measurable_eval_coord t i).aemeasurable,
      variance_of_integral_eq_zero (measurable_eval_coord t i).aemeasurable
        (integral_eval_bridgeLaw ι i t)] at hc
    rw [hc]
    simp only [ite_true, min_self]
    ring
  have hsq : ∀ b : WienerPath ι, ‖b t‖ ^ 2 = ∑ i, (b t i) ^ 2 := fun b => by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun i _ => (hmem i).integrable_sq)]
  simp [h1]

/-- The function `b ↦ ‖b_t‖²` is integrable for the bridge law. -/
theorem integrable_norm_sq_eval_bridgeLaw (t : unitInterval) :
    Integrable (fun b : WienerPath ι => ‖b t‖ ^ 2) (bridgeLaw ι) := by
  classical
  have hmem : ∀ i, MemLp (fun b : WienerPath ι => b t i) 2 (bridgeLaw ι) := fun i =>
    ((isGaussianProcess_bridgeLaw ι).hasGaussianLaw_eval (i, t)).memLp_two
  have hsq : ∀ b : WienerPath ι, ‖b t‖ ^ 2 = ∑ i, (b t i) ^ 2 := fun b => by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  simp_rw [hsq]
  exact integrable_finsetSum _ (fun i _ => (hmem i).integrable_sq)

/-- The `ℝ≥0∞` form of the second moment of the bridge. -/
theorem lintegral_norm_sq_eval_bridgeLaw (t : unitInterval) :
    ∫⁻ b, ENNReal.ofReal (‖b t‖ ^ 2) ∂(bridgeLaw ι) =
      ENNReal.ofReal (Fintype.card ι * ((t : ℝ) * (1 - (t : ℝ)))) := by
  rw [← integral_norm_sq_eval_bridgeLaw t,
    ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_eval_bridgeLaw t)
      (ae_of_all _ fun b => sq_nonneg _)]

variable {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The path at time `t` is the bridge plus `t` times the endpoint, so
`W₁ - W_t = (1 - t) W₁ - b_t`. -/
theorem eval_one_sub_eval (w : WienerPath ι) (t : unitInterval) :
    w 1 - w t = (1 - (t : ℝ)) • w 1 - bridgeMap w t := by
  simp only [bridgeMap_apply, sub_smul, one_smul]
  abel

/-- **Second moment of the future increment under the tilt:**
`E_P ‖W₁ - W_t‖² ≤ 2 (1 - t)² E_P ‖W₁‖² + 2 d t (1 - t)`. -/
theorem lintegral_norm_sq_sub_eval_le (hf : IsEndpointDensity f) (t : unitInterval) :
    ∫⁻ w, ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂(endpointTilt ι f) ≤
      ENNReal.ofReal (2 * (1 - (t : ℝ)) ^ 2) *
          ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal (2 * (Fintype.card ι * ((t : ℝ) * (1 - (t : ℝ))))) := by
  have hm1 : Measurable fun w : WienerPath ι => ENNReal.ofReal (‖w 1‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_eval_one.norm.pow_const 2)
  have hm2 : Measurable fun w : WienerPath ι => ENNReal.ofReal (‖bridgeMap w t‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_eval_const t).measurable.comp measurable_bridgeMap).norm.pow_const 2)
  have hpt : ∀ w : WienerPath ι, ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ≤
      ENNReal.ofReal (2 * (1 - (t : ℝ)) ^ 2) * ENNReal.ofReal (‖w 1‖ ^ 2) +
        ENNReal.ofReal 2 * ENNReal.ofReal (‖bridgeMap w t‖ ^ 2) := by
    intro w
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [eval_one_sub_eval]
    have h1 : ‖(1 - (t : ℝ)) • w 1 - bridgeMap w t‖ ≤
        |1 - (t : ℝ)| * ‖w 1‖ + ‖bridgeMap w t‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : (|1 - (t : ℝ)| * ‖w 1‖ + ‖bridgeMap w t‖) ^ 2 ≤
        2 * (|1 - (t : ℝ)| * ‖w 1‖) ^ 2 + 2 * ‖bridgeMap w t‖ ^ 2 := by
      nlinarith [sq_nonneg (|1 - (t : ℝ)| * ‖w 1‖ - ‖bridgeMap w t‖)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : (|1 - (t : ℝ)| * ‖w 1‖) ^ 2 = (1 - (t : ℝ)) ^ 2 * ‖w 1‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    nlinarith
  calc ∫⁻ w, ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂(endpointTilt ι f)
      ≤ ∫⁻ w, (ENNReal.ofReal (2 * (1 - (t : ℝ)) ^ 2) * ENNReal.ofReal (‖w 1‖ ^ 2) +
        ENNReal.ofReal 2 * ENNReal.ofReal (‖bridgeMap w t‖ ^ 2)) ∂(endpointTilt ι f) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * (1 - (t : ℝ)) ^ 2) *
          ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal 2 *
          ∫⁻ w, ENNReal.ofReal (‖bridgeMap w t‖ ^ 2) ∂(endpointTilt ι f) := by
        rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hm2]
    _ = _ := by
        congr 1
        have hb : ∫⁻ w, ENNReal.ofReal (‖bridgeMap w t‖ ^ 2) ∂(endpointTilt ι f) =
            ∫⁻ b, ENNReal.ofReal (‖b t‖ ^ 2) ∂(bridgeLaw ι) := by
          rw [← lintegral_map (f := fun b : WienerPath ι => ENNReal.ofReal (‖b t‖ ^ 2))
            (ENNReal.measurable_ofReal.comp
              (((continuous_eval_const t).measurable).norm.pow_const 2)) measurable_bridgeMap,
            map_bridgeMap_endpointTilt hf.measurable hf.lintegral_eq_one]
        rw [hb, lintegral_norm_sq_eval_bridgeLaw, ← ENNReal.ofReal_mul (by norm_num)]

/-- The future increment `W₁ - W_t` is square integrable under the tilt of an endpoint density
(finite entropy). -/
theorem lintegral_norm_sq_sub_eval_lt_top (hf : IsEndpointDensity f) (t : unitInterval) :
    ∫⁻ w, ENNReal.ofReal (‖w 1 - w t‖ ^ 2) ∂(endpointTilt ι f) < ∞ :=
  lt_of_le_of_lt (lintegral_norm_sq_sub_eval_le hf t)
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_norm_sq_endpointTilt_lt_top hf), ENNReal.ofReal_lt_top⟩)

/-- An a.e. strongly measurable function whose second moment `∫⁻ ofReal (‖X‖²)` is finite is in
`L²` (no finiteness assumption on the measure; the conclusion is only `MemLp X 2 μ`). This is the
`ofReal (‖X‖ ^ 2)` form of L49's `QD.FollmerDrift.Follmer.memLp_two_iff_lintegral_enorm_sq_lt_top` (which is
stated with `‖X‖ₑ ^ 2`). -/
theorem memLp_two_of_lintegral_norm_sq_lt_top {Ω E' : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E'] {μ : Measure Ω} {X : Ω → E'} (hX : AEStronglyMeasurable X μ)
    (h : ∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 2) ∂μ < ∞) : MemLp X 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hX]
  exact (lintegral_ofReal_ne_top_iff_integrable (hX.norm.pow 2)
    (ae_of_all _ fun _ => sq_nonneg _)).1 h.ne

end SecondMoment

end QD.FollmerDrift.BridgeLift
