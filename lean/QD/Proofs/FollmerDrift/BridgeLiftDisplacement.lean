module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftProcess
public import QD.Proofs.FollmerDrift.FollmerCompensated
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.Probability.Moments.Variance

/-!
# The uncentred displacement and its costs

For a drift
`β : Ω → [0,1] → E` on a probability space `(Ω, P)` the **displacement** is the time integral
`Δ = ∫₀¹ β` (`Z - Z⁰` of the source, where `Z = W₁` is the endpoint and `Z⁰ = B₁` the endpoint of
the compensated path). Its two **uncentred** costs are computed on the same displacement:

* `directionalCost P Δ v = ∫⁻ ‖⟪v, Δ⟫‖ₑ² dP`, the directional cost `D_full(v) = E|v · Δ|²`;
* `displacementTrace P Δ = ∫⁻ ‖Δ‖ₑ² dP`, the trace `E|Δ|²`.

Both are `ℝ≥0∞`-valued, defined by the literal formula for every function `Δ : Ω → E` (no
integrability side conditions, no default branch), and independent of the representative of `Δ`
(`directionalCost_congr_ae`).

## Main definitions

* `displacement P β hβ hint`: the displacement as an almost-everywhere class in `Ω →ₘ[P] E`
  (`E` any complete second countable real inner product space, e.g. `EuclideanSpace ℝ ι`), for a
  jointly measurable drift that is Lebesgue integrable in time for `P`-almost every `ω`: the
  time-one value of L49's `QD.FollmerDrift.Follmer.integratedPath`. Following the convention of L49 the
  integrability is an *argument*, so no value of the Bochner integral at a non-integrable drift
  enters; it is characterized by `displacement_spec` and `eq_displacement_iff`.
* `directionalCost`, `displacementTrace`.

## Main results

* `sum_directionalCost_eq_displacementTrace`: for every orthonormal basis `b` of `E`,
  `∑_j D_full(b_j) = E|Δ|²` (Parseval, for `Δ` almost everywhere measurable).
* `directionalCost_le_enorm_sq_mul_displacementTrace`: `D_full(v) ≤ ‖v‖² E|Δ|²`
  (Cauchy–Schwarz); `directionalCost_le_displacementTrace_of_norm_eq_one` for unit `v`.
* `displacementTrace_le_lintegral_lintegral_enorm_sq` and `displacementTrace_displacement_le`:
  `E|∫₀¹ β|² ≤ E ∫₀¹ |β_s|² ds` (Cauchy–Schwarz / Jensen on the unit interval), in `ℝ≥0∞`, so the
  right side may be `∞`.
* `directionalCost_eq_zero_of_subsingleton`, `displacementTrace_eq_zero_of_subsingleton` and the
  `IsEmpty ι` forms: **zero white space has trace and directional cost zero.**
* `displacement_ae_eq_apply_one_sub_compensatedPathClass`: **the identification with the
  compensated path**, `Δ = W₁ - B₁` almost surely, for `B = compensatedPathClass …` of L49.
* `lintegral_inv_sqrt_one_sub_lt_top`, `lintegral_enorm_heatDrift_eval_le`,
  `ae_integrable_driftProcess`: the heat drift is almost surely Lebesgue integrable on `[0,1]`
  for every endpoint density (first moment bound `E_P |β_t(W_t)| ≤ E_P |W₁|² +
  (d + 1)(1 - t)^{-1/2}` from L51's mean-square bound), so the class `displacement` of the heat
  drift exists without any hypothesis; `displacementTrace_displacement_driftProcess_le` and
  `displacement_driftProcess_ae_eq` are stated without a time-integrability hypothesis.
* `ae_integrable_of_lintegral_lintegral_ne_top`: finite energy gives the almost sure time
  integrability that the construction of `displacement` asks for.
-/

@[expose] public section

open MeasureTheory QD.FollmerDrift.Follmer QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open scoped ENNReal unitInterval

namespace QD.FollmerDrift.BridgeLift

/-! ### The costs of a displacement -/

section Costs

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {P : Measure Ω} {Δ Δ' : Ω → E}

end Costs

section ZeroDimensional

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι] [IsEmpty ι]

end ZeroDimensional

/-! ### The time integral, Jensen on the unit interval -/

section Jensen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Jensen

/-! ### The displacement as a class -/

section Displacement

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

variable {P : Measure Ω} {β : Ω → unitInterval → E} (hβ : Measurable (Function.uncurry β))
  (hint : ∀ᵐ ω ∂P, Integrable (β ω) volume)
include hβ hint

end Displacement

/-! ### The trace against the energy -/

section Energy

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
  {β : Ω → unitInterval → E}

variable [CompleteSpace E]

/-! ### The identification with the compensated path -/

end Energy

/-! ### The heat drift under the endpoint tilt -/

section InvSqrt

/-- `∫₀¹ (1 - t)^{-1/2} dt < ∞` on the unit interval. -/
theorem lintegral_inv_sqrt_one_sub_lt_top :
    ∫⁻ t : unitInterval, ENNReal.ofReal (1 / Real.sqrt (1 - (t : ℝ))) < ∞ := by
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (1 / Real.sqrt x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div Real.continuous_sqrt.measurable)
  have h1 : ∫⁻ t : unitInterval, ENNReal.ofReal (1 / Real.sqrt (1 - (t : ℝ))) =
      ∫⁻ t : unitInterval, ENNReal.ofReal (1 / Real.sqrt (t : ℝ)) := by
    have key := unitInterval.measurePreserving_symm.lintegral_comp
      (f := fun t : unitInterval => ENNReal.ofReal (1 / Real.sqrt (1 - (t : ℝ))))
      (hg.comp (measurable_const.sub measurable_subtype_coe))
    rw [← key]
    simp [unitInterval.coe_symm_eq]
  have h2 : ∫⁻ t : unitInterval, ENNReal.ofReal (1 / Real.sqrt (t : ℝ)) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt x) :=
    unitInterval.measurePreserving_coe.lintegral_comp_emb unitInterval.measurableEmbedding_coe
      (fun x : ℝ => ENNReal.ofReal (1 / Real.sqrt x))
  rw [h1, h2, setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
  have e : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt x) =
      ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le, one_div]
  rw [setLIntegral_congr_fun measurableSet_Ioo e]
  exact hint.lintegral_lt_top

end InvSqrt

section HeatDrift

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- First moment of the heat drift for every endpoint density (from L51's mean-square bound):
`E_P |β_t(W_t)| ≤ E_P|W₁|² + (d + 1) (1 - t)^{-1/2}`. -/
theorem lintegral_enorm_heatDrift_eval_le (hf : IsEndpointDensity f) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    ∫⁻ w, ‖heatDrift f hf t ht (w t)‖ₑ ∂(endpointTilt ι f) ≤
      ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal (Fintype.card ι + 1) * ENNReal.ofReal (1 / Real.sqrt (1 - (t : ℝ))) := by
  have := hf.isProbabilityMeasure_endpointTilt
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 ht
  set c := Real.sqrt (1 - (t : ℝ)) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hcc : c * c = 1 - (t : ℝ) := Real.mul_self_sqrt (by linarith)
  set M := ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f)
  have hβm : Measurable fun w : WienerPath ι => heatDrift f hf t ht (w t) :=
    measurable_heatDrift_eval' hf ht
  -- pointwise AM-GM: ‖b‖ ≤ 1/(2c) + (c/2) ‖b‖²
  have hpt : ∀ w : WienerPath ι, ‖heatDrift f hf t ht (w t)‖ₑ ≤
      ENNReal.ofReal (1 / (2 * c)) +
        ENNReal.ofReal (c / 2) * ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) := by
    intro w
    set b := ‖heatDrift f hf t ht (w t)‖
    have hb : b ≤ 1 / (2 * c) + c / 2 * b ^ 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c * b - 1)]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsq := lintegral_norm_sq_heatDrift_le_of_le hf ht le_rfl h1
  calc ∫⁻ w, ‖heatDrift f hf t ht (w t)‖ₑ ∂(endpointTilt ι f)
      ≤ ∫⁻ w, (ENNReal.ofReal (1 / (2 * c)) +
          ENNReal.ofReal (c / 2) * ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2))
          ∂(endpointTilt ι f) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (2 * c)) + ENNReal.ofReal (c / 2) *
          ∫⁻ w, ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) ∂(endpointTilt ι f) := by
        have hq : Measurable fun w : WienerPath ι =>
            ENNReal.ofReal (‖heatDrift f hf t ht (w t)‖ ^ 2) :=
          ENNReal.measurable_ofReal.comp (hβm.norm.pow_const 2)
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ hq]
        simp
    _ ≤ ENNReal.ofReal (1 / (2 * c)) + ENNReal.ofReal (c / 2) *
          (ENNReal.ofReal 2 * M + ENNReal.ofReal (2 * (Fintype.card ι * ((t : ℝ) /
            (1 - (t : ℝ)))))) := by gcongr
    _ = ENNReal.ofReal c * M + (ENNReal.ofReal (1 / (2 * c)) +
          ENNReal.ofReal (c / 2 * (2 * (Fintype.card ι * ((t : ℝ) / (1 - (t : ℝ))))))) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
    _ ≤ 1 * M + ENNReal.ofReal (Fintype.card ι + 1) * ENNReal.ofReal (1 / c) := by
        gcongr
        · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc1
        · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht' : (t : ℝ) / (1 - (t : ℝ)) = (t : ℝ) / (c * c) := by rw [hcc]
          rw [ht']
          have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
          have : c / 2 * (2 * (Fintype.card ι * ((t : ℝ) / (c * c)))) =
              Fintype.card ι * (t : ℝ) / c := by field_simp
          rw [this]
          have h2 : 1 / (2 * c) ≤ 1 / c := by
            gcongr; linarith
          have h3 : Fintype.card ι * (t : ℝ) / c ≤ Fintype.card ι * (1 / c) := by
            rw [mul_one_div]; gcongr; nlinarith
          nlinarith
    _ = M + ENNReal.ofReal (Fintype.card ι + 1) * ENNReal.ofReal (1 / Real.sqrt (1 - (t : ℝ))) := by
        rw [one_mul]

/-- **Time integrability of the heat drift, without E14.** For every endpoint density `f`, the
heat drift `β = driftProcess f hf` is, `P`-almost surely under `P = f(W₁) 𝒲`, Lebesgue integrable
on `[0,1]`. The proof uses only the mean-square bound of L51
(`lintegral_norm_sq_heatDrift_le_of_le`) and the finite second moment of the endpoint
(`lintegral_norm_sq_endpointTilt_lt_top`); no energy identity is involved. -/
theorem ae_integrable_driftProcess (hf : IsEndpointDensity f) :
    ∀ᵐ w ∂(endpointTilt ι f), Integrable (driftProcess f hf w) (volume : Measure unitInterval) := by
  have := hf.isProbabilityMeasure_endpointTilt
  set M := ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f)
  have hM : M ≠ ∞ := by
    exact (lintegral_norm_sq_endpointTilt_lt_top hf).ne
  have hm := measurable_driftProcess hf
  have hm2 : Measurable (Function.uncurry fun (w : WienerPath ι) (s : unitInterval) =>
      ‖driftProcess f hf w s‖ₑ) := hm.enorm
  have hgm : Measurable fun s : unitInterval => ENNReal.ofReal (1 / Real.sqrt (1 - (s : ℝ))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub measurable_subtype_coe)))
  have hE : ∫⁻ w, ∫⁻ s, ‖driftProcess f hf w s‖ₑ ∂(volume : Measure unitInterval)
      ∂(endpointTilt ι f) ≠ ∞ := by
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    refine ne_top_of_le_ne_top (b := M + ENNReal.ofReal (Fintype.card ι + 1) *
      ∫⁻ s : unitInterval, ENNReal.ofReal (1 / Real.sqrt (1 - (s : ℝ)))) ?_ ?_
    · exact ENNReal.add_ne_top.2 ⟨hM, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        lintegral_inv_sqrt_one_sub_lt_top.ne⟩
    · calc ∫⁻ s, ∫⁻ w, ‖driftProcess f hf w s‖ₑ ∂(endpointTilt ι f) ∂(volume : Measure unitInterval)
          ≤ ∫⁻ s : unitInterval, (M + ENNReal.ofReal (Fintype.card ι + 1) *
              ENNReal.ofReal (1 / Real.sqrt (1 - (s : ℝ)))) := by
            refine lintegral_mono fun s => ?_
            by_cases hs : s ∈ Set.Ioo (0 : unitInterval) 1
            · simp_rw [driftProcess_of_mem _ _ hs]
              exact lintegral_enorm_heatDrift_eval_le hf hs
            · have : ∀ w, driftProcess f hf w s = 0 := fun w => by simp [driftProcess, hs]
              simp [this]
        _ = M + ENNReal.ofReal (Fintype.card ι + 1) *
              ∫⁻ s : unitInterval, ENNReal.ofReal (1 / Real.sqrt (1 - (s : ℝ))) := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul _ hgm]
            simp
  have hmeas : Measurable fun w => ∫⁻ s, ‖driftProcess f hf w s‖ₑ
      ∂(volume : Measure unitInterval) := hm2.lintegral_prod_right'
  filter_upwards [ae_lt_top hmeas hE] with w hw
  exact ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable, hw⟩

end HeatDrift

end QD.FollmerDrift.BridgeLift
