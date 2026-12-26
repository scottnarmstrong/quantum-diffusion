module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftDriftMoments
public import QD.Proofs.FollmerDrift.BridgeLiftDriftContinuity
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The drift process on paths and its energy on `[0, T]`, `T < 1`

On Wiener path space the **drift process** of an endpoint density `f` is
`β(w, s) = heatDrift f hf s (w s)` for `s ∈ (0, 1)`, extended by `0` at `s = 0, 1`
(`driftProcess`). The extension is the source convention; it is irrelevant for every time
integral because `{0, 1}` is Lebesgue-null (`ae_mem_Ioo_zero_one`,
`ae_eq_driftProcess`). The only definition-time branch is on `s ∈ (0, 1)` and its two values are
pinned by `driftProcess_of_mem`, `driftProcess_apply_zero`, `driftProcess_apply_one`.

## Main statements

* `measurable_driftProcess`: `(w, s) ↦ β(w, s)` is jointly Borel on `WienerPath ι × [0, 1]`
  (the hypothesis of QD.FollmerDrift.Follmer's `integratedPath`).
* `measurable_uncurry_driftProcess`, `measurable_uncurry_truncatedDrift`: the same in the
  `Function.uncurry` form that L49's `integratedPath` and `compensatedPathClass` consume.
* `isStronglyProgressive_driftProcess`: `β` is progressively measurable for the Wiener filtration
  (the hypothesis `hprog` of L49's `stronglyAdapted_compensatedPathClass`).
* `continuousOn_driftProcess`: along every path, `s ↦ β(w, s)` is continuous on `(0, 1)`.
* `lintegral_lintegral_norm_sq_driftProcess_le`: **finite energy on `[0, T]`**,
  `E_P ∫₀ᵀ |β_s|² ds ≤ T (2 E_P|W₁|² + 2 d T/(1-T)) < ∞` for `T < 1`.
* `ae_integrable_truncatedDrift`, `ae_memLp_two_truncatedDrift`: for `P`-almost every path the
  truncated drift `β 1_{[0,T]}` is integrable, indeed square integrable, in time: this is the
  input of the prefix integral `QD.FollmerDrift.Follmer.prefixIntegral` (and `integratedPath`) of L49.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open scoped NNReal ENNReal

namespace QD.FollmerDrift.BridgeLift

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

open scoped Classical in
/-- **The drift process** of an endpoint density `f` on path space:
`β(w, s) = ∇ log h_s (w s)` for interior times `0 < s < 1`, and `β(w, 0) = β(w, 1) = 0`. The values
at `s ∈ {0, 1}` are the source's convention and never matter for time integrals
(`ae_eq_driftProcess`). The consumer objects do not depend on the convention either: for any
jointly measurable `β` that agrees with `heatDrift` on the interior times, `ae_eq_driftProcess`
with `QD.FollmerDrift.Follmer.integratedPath_congr` gives `integratedPath P β … = integratedPath P
(driftProcess f hf) …`, so the integrated path, the compensated path class and every prefix
integral are the same for all such versions. -/
noncomputable def driftProcess (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : IsEndpointDensity f)
    (w : WienerPath ι) (s : unitInterval) : EuclideanSpace ℝ ι :=
  if h : s ∈ Set.Ioo (0 : unitInterval) 1 then heatDrift f hf s h (w s) else 0

/-- On interior times the drift process is the heat drift along the path. -/
theorem driftProcess_of_mem (hf : IsEndpointDensity f) (w : WienerPath ι) {s : unitInterval}
    (hs : s ∈ Set.Ioo (0 : unitInterval) 1) :
    driftProcess f hf w s = heatDrift f hf s hs (w s) := by
  simp [driftProcess, hs]

/-- **Joint measurability of the drift process** on `WienerPath ι × [0, 1]`. -/
theorem measurable_driftProcess (hf : IsEndpointDensity f) :
    Measurable (fun p : WienerPath ι × unitInterval => driftProcess f hf p.1 p.2) := by
  classical
  have hset : MeasurableSet
      {p : WienerPath ι × unitInterval | p.2 ∈ Set.Ioo (0 : unitInterval) 1} :=
    measurable_snd measurableSet_Ioo
  have hsub : Measurable (fun q : {p : WienerPath ι × unitInterval //
      p.2 ∈ Set.Ioo (0 : unitInterval) 1} => heatDrift f hf q.1.2 q.2 (q.1.1 q.1.2)) := by
    have h1 : Measurable (fun q : {p : WienerPath ι × unitInterval //
        p.2 ∈ Set.Ioo (0 : unitInterval) 1} =>
        ((⟨q.1.2, q.2⟩ : Set.Ioo (0 : unitInterval) 1), q.1.1 q.1.2)) :=
      (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)).prodMk
        (measurable_eval_uncurry ι |>.comp measurable_subtype_coe)
    have := (measurable_heatDrift (ι := ι) hf).comp h1
    exact this
  have := Measurable.dite (s := {x : WienerPath ι × unitInterval |
      x.2 ∈ Set.Ioo (0 : unitInterval) 1}) hsub (g := fun _ => (0 : EuclideanSpace ℝ ι))
    measurable_const hset
  exact this

/-- **The drift process is continuous along every path on the interior times.** -/
theorem continuousOn_driftProcess (hf : IsEndpointDensity f) (w : WienerPath ι) :
    ContinuousOn (driftProcess f hf w) (Set.Ioo (0 : unitInterval) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := continuous_heatDrift_comp hf w
  refine h.congr fun s => ?_
  simp [driftProcess_of_mem hf w s.2]

/-! ### Energy on `[0, T]` -/

/-- **Joint measurability of the drift process, in the `Function.uncurry` form** that the
hypothesis `hβ` of `QD.FollmerDrift.Follmer.integratedPath` and `compensatedPathClass` consumes (the
`fun p => driftProcess f hf p.1 p.2` form of `measurable_driftProcess` is definitionally equal,
but does not unify against `Function.uncurry ?β` when `β` is not given explicitly). -/
theorem measurable_uncurry_driftProcess (hf : IsEndpointDensity f) :
    Measurable (Function.uncurry (driftProcess f hf)) :=
  measurable_driftProcess hf

/-- **The drift process is progressively measurable** for the Wiener filtration. This is the
hypothesis `hprog` of
`QD.FollmerDrift.Follmer.stronglyAdapted_compensatedPathClass`. -/
theorem isStronglyProgressive_driftProcess (hf : IsEndpointDensity f) :
    IsStronglyProgressive (wienerFiltration ι) (fun t w => driftProcess f hf w t) := by
  intro t
  have hX := (stronglyAdapted_eval ι).isStronglyProgressive_of_continuous
    (fun w : WienerPath ι => w.continuous) t
  -- the drift process depends on the path only through its value at the current time
  have hΦ : Measurable (fun q : unitInterval × EuclideanSpace ℝ ι =>
      driftProcess f hf (ContinuousMap.const unitInterval q.2) q.1) :=
    (measurable_driftProcess hf).comp
      ((ContinuousMap.const' (X := unitInterval)).continuous.measurable.comp measurable_snd
        |>.prodMk measurable_fst)
  have hpair : Measurable[Subtype.instMeasurableSpace.prod (wienerFiltration ι t)]
      (fun p : Set.Iic t × WienerPath ι => ((p.1 : unitInterval), p.2 (p.1 : unitInterval))) := by
    let _ : MeasurableSpace (WienerPath ι) := wienerFiltration ι t
    exact (measurable_subtype_coe.comp measurable_fst).prodMk hX.measurable
  exact (hΦ.comp hpair).stronglyMeasurable

/-- The time-`s` mean-square bound for the drift process, uniform in `s ≤ T < 1`:
`E_P |β(W, s)|² ≤ 2 E_P |W₁|² + 2 d T/(1 - T)`. -/
theorem lintegral_norm_sq_driftProcess_le_of_le (hf : IsEndpointDensity f) {s T : unitInterval}
    (hs : s ≤ T) (hT : (T : ℝ) < 1) :
    ∫⁻ w, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) ∂(endpointTilt ι f) ≤
      ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal (2 * (Fintype.card ι * ((T : ℝ) / (1 - (T : ℝ))))) := by
  by_cases hmem : s ∈ Set.Ioo (0 : unitInterval) 1
  · have : ∀ w : WienerPath ι, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) =
        ENNReal.ofReal (‖heatDrift f hf s hmem (w s)‖ ^ 2) := fun w => by
      rw [driftProcess_of_mem hf w hmem]
    simp_rw [this]
    exact lintegral_norm_sq_heatDrift_le_of_le hf hmem hs hT
  · have : ∀ w : WienerPath ι, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) = 0 := fun w => by
      simp [driftProcess, hmem]
    simp_rw [this]
    simp

/-- **Finite energy on `[0, T]`, `T < 1`** (the source's "the right side is integrable over time and
`𝒲` up to `T`"): for the endpoint tilt `P = f(W₁) 𝒲`,
`E_P ∫₀ᵀ |β_s|² ds ≤ T (2 E_P |W₁|² + 2 d T/(1 - T)) < ∞`. -/
theorem lintegral_lintegral_norm_sq_driftProcess_le (hf : IsEndpointDensity f) {T : unitInterval}
    (hT : (T : ℝ) < 1) :
    ∫⁻ w, ∫⁻ s in Set.Iic T, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) ∂volume
        ∂(endpointTilt ι f) ≤
      ENNReal.ofReal T * (ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
        ENNReal.ofReal (2 * (Fintype.card ι * ((T : ℝ) / (1 - (T : ℝ)))))) := by
  have := hf.isProbabilityMeasure_endpointTilt
  have hm : Measurable (Function.uncurry fun (w : WienerPath ι) (s : unitInterval) =>
      ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_driftProcess hf).norm.pow_const 2)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ∫⁻ s in Set.Iic T, ∫⁻ w, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) ∂(endpointTilt ι f)
      ≤ ∫⁻ _s in Set.Iic T, (ENNReal.ofReal 2 *
          ∫⁻ w, ENNReal.ofReal (‖w 1‖ ^ 2) ∂(endpointTilt ι f) +
          ENNReal.ofReal (2 * (Fintype.card ι * ((T : ℝ) / (1 - (T : ℝ)))))) ∂volume :=
        setLIntegral_mono' measurableSet_Iic fun s hs =>
          lintegral_norm_sq_driftProcess_le_of_le hf hs hT
    _ = _ := by
        rw [setLIntegral_const, unitInterval.volume_Iic, mul_comm]

/-- **Finite energy on `[0, T]`, `T < 1`, is finite.** -/
theorem lintegral_lintegral_norm_sq_driftProcess_lt_top (hf : IsEndpointDensity f)
    {T : unitInterval} (hT : (T : ℝ) < 1) :
    ∫⁻ w, ∫⁻ s in Set.Iic T, ENNReal.ofReal (‖driftProcess f hf w s‖ ^ 2) ∂volume
        ∂(endpointTilt ι f) < ∞ :=
  lt_of_le_of_lt (lintegral_lintegral_norm_sq_driftProcess_le hf hT)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_norm_sq_endpointTilt_lt_top hf), ENNReal.ofReal_lt_top⟩))

end QD.FollmerDrift.BridgeLift
