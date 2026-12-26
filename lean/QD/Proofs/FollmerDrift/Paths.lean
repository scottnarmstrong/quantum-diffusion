module

public import QD.Defs.M2.Directions
public import QD.Proofs.FollmerDrift.Drift
public import QD.Proofs.FollmerDrift.FollmerBrownian
public import QD.Proofs.FollmerDrift.EndpointHeatDensity

/-!
# The increments of a Brownian family after a time `t`, rescaled to `[0, 1]`

For a Brownian family `W` for `ℱ` with continuous paths and `t < T`: the path
`r ↦ (T - t)^{-1/2} (W_{t + r (T - t)} - W_t)` on `[0, 1]` (`scaledPath`) has Wiener law
(`map_scaledPath`); the increments after `t` are the gluing of this path and of the increments after
`T` (`incrAfter_eq_glue`); the pair is independent of `ℱ t`, with the product law
(`indep_pathPair`, `map_pathPair`). Then the freezing identity for a random element known at time `t`
(`setLIntegral_freeze`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open QD.FollmerDrift.Follmer (IsBrownianMotion)
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]

/-- The vector `W_t ∈ ℝ^κ`. -/
def vecAt (W : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun i => W i t ω

/-- The increments after `t`: `(i, u) ↦ W i (t + u) - W i t`. -/
def incrAfter (W : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : κ → ℝ≥0 → ℝ :=
  fun i u => W i (t + u) ω - W i t ω

lemma continuous_timeAt (t T : ℝ≥0) : Continuous (timeAt t T) :=
  continuous_const.add (continuous_unitNN.mul continuous_const)

lemma timeAt_mono (t T : ℝ≥0) : Monotone (timeAt t T) := by
  intro a b h
  unfold timeAt
  gcongr
  exact h

lemma le_timeAt (t T : ℝ≥0) (r : unitInterval) : t ≤ timeAt t T r := le_self_add

lemma timeAt_le {t T : ℝ≥0} (htT : t ≤ T) (r : unitInterval) : timeAt t T r ≤ T := by
  rw [← NNReal.coe_le_coe, coe_timeAt htT]
  have h1 : (r : ℝ) * ((T : ℝ) - t) ≤ 1 * ((T : ℝ) - t) :=
    mul_le_mul_of_nonneg_right r.2.2 (sub_nonneg.2 (NNReal.coe_le_coe.2 htT))
  linarith

lemma timeAt_one {t T : ℝ≥0} (htT : t ≤ T) : timeAt t T 1 = T := by
  simp [timeAt, show unitNN 1 = 1 from NNReal.eq rfl, add_tsub_cancel_of_le htT]

/-- The rescaled increments `r ↦ (T - t)^{-1/2} (W_{t + r (T - t)} - W_t)`. -/
noncomputable def scaledFun (W : κ → ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) (ω : Ω) (r : unitInterval) :
    EuclideanSpace ℝ κ :=
  (Real.sqrt ((T : ℝ) - t))⁻¹ • (vecAt W (timeAt t T r) ω - vecAt W t ω)

/-- The rescaled path `r ↦ (T - t)^{-1/2} (W_{t + r (T - t)} - W_t)` on `[0, 1]`. -/
noncomputable def scaledPath (W : κ → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous fun t => W i t ω)
    (t T : ℝ≥0) (ω : Ω) : WienerPath κ :=
  ⟨scaledFun W t T ω, by
    have h1 : Continuous fun r => vecAt W (timeAt t T r) ω :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hc i ω).comp (continuous_timeAt t T))
    change Continuous fun r => (Real.sqrt ((T : ℝ) - t))⁻¹ • (vecAt W (timeAt t T r) ω - vecAt W t ω)
    exact (continuous_const : Continuous fun _ : unitInterval => (Real.sqrt ((T : ℝ) - t))⁻¹).smul
      (h1.sub continuous_const)⟩

variable {W : κ → ℝ≥0 → Ω → ℝ} {hc : ∀ i ω, Continuous fun t => W i t ω} {t T : ℝ≥0}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma scaledPath_apply (ω : Ω) (r : unitInterval) :
    scaledPath W hc t T ω r =
      (Real.sqrt ((T : ℝ) - t))⁻¹ • WithLp.toLp 2 (fun i => incrAfter W t ω i (unitNN r * (T - t))) := by
  change scaledFun W t T ω r = _
  ext i
  simp [scaledFun, vecAt, incrAfter, timeAt]

/-- Gluing a path on `[0, 1]` (rescaled to `[0, τ]`) and increments after `τ`. -/
noncomputable def glue (τ : ℝ≥0) (γ : WienerPath κ) (z : κ → ℝ≥0 → ℝ) : κ → ℝ≥0 → ℝ :=
  fun i u => if u ≤ τ then Real.sqrt τ * γ (Set.projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / τ)) i
    else Real.sqrt τ * γ 1 i + z i (u - τ)

lemma measurable_glue (τ : ℝ≥0) :
    Measurable fun p : WienerPath κ × (κ → ℝ≥0 → ℝ) => glue τ p.1 p.2 := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => ?_
  have hev : ∀ r : unitInterval, Measurable fun p : WienerPath κ × (κ → ℝ≥0 → ℝ) => p.1 r i :=
    fun r => ((PiLp.continuous_apply 2 (fun _ : κ => ℝ) i).comp (continuous_eval_const r)).measurable.comp measurable_fst
  by_cases hu : u ≤ τ
  · simp only [glue, hu, ↓reduceIte]
    exact (hev _).const_mul _
  · simp only [glue, hu, ↓reduceIte]
    exact ((hev _).const_mul _).add ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd))

/-- `t + (u / (T - t)) (T - t) = t + u` for `u ≤ T - t`. -/
lemma timeAt_projIcc {u : ℝ≥0} (htT : t < T) (hu : u ≤ T - t) :
    timeAt t T (Set.projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / (T - t : ℝ≥0))) = t + u := by
  have hτ : (0 : ℝ) < ((T - t : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_pos]; exact tsub_pos_of_lt htT
  have hmem : (u : ℝ) / (T - t : ℝ≥0) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg u.2 hτ.le, (div_le_one hτ).2 (NNReal.coe_le_coe.2 hu)⟩
  rw [← NNReal.coe_inj, coe_timeAt htT.le, Set.projIcc_of_mem _ hmem, NNReal.coe_add]
  rw [← NNReal.coe_sub htT.le]
  field_simp

/-- **The increments after `t` are the gluing** of the rescaled path on `[t, T]` and of the increments
after `T`. -/
lemma incrAfter_eq_glue (htT : t < T) (ω : Ω) :
    incrAfter W t ω = glue (T - t) (scaledPath W hc t T ω) (incrAfter W T ω) := by
  have hτ : 0 < Real.sqrt (((T - t : ℝ≥0) : ℝ)) :=
    Real.sqrt_pos.2 (by rw [NNReal.coe_pos]; exact tsub_pos_of_lt htT)
  have hcoe : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub htT.le
  funext i u
  by_cases hu : u ≤ T - t
  · simp only [glue, hu, ↓reduceIte]
    change _ = _ * (scaledFun W t T ω _) i
    simp only [scaledFun, timeAt_projIcc htT hu, vecAt, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, incrAfter]
    rw [← hcoe]
    field_simp
  · simp only [glue, hu, ↓reduceIte]
    change _ = _ * (scaledFun W t T ω 1) i + _
    simp only [scaledFun, timeAt_one htT.le, vecAt, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, incrAfter]
    have hTu : T + (u - (T - t)) = t + u := by
      rw [not_le] at hu
      rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_sub hu.le, NNReal.coe_add, hcoe]
      ring
    rw [hTu, ← hcoe]
    field_simp
    ring

omit [Fintype κ] in
/-- `incrAfter W T` is a function of `incrAfter W t` for `t ≤ T`. -/
lemma incrAfter_eq_of_le (htT : t ≤ T) (ω : Ω) :
    incrAfter W T ω = fun i u => incrAfter W t ω i (T - t + u) - incrAfter W t ω i (T - t) := by
  funext i u
  simp only [incrAfter, ← add_assoc, add_tsub_cancel_of_le htT]
  ring

omit [Fintype κ] in
lemma measurable_incrAfter_comap (htT : t ≤ T) :
    Measurable[MeasurableSpace.comap (incrAfter W t) inferInstance] (incrAfter W T) := by
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (incrAfter W t) inferInstance
  have h : Measurable (incrAfter W t) := comap_measurable _
  have e : incrAfter W T = fun ω i u => incrAfter W t ω i (T - t + u) - incrAfter W t ω i (T - t) :=
    funext (incrAfter_eq_of_le htT)
  rw [e]
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => ?_
  exact ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp h)).sub
    ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp h))

lemma measurable_scaledPath_comap :
    Measurable[MeasurableSpace.comap (incrAfter W t) inferInstance] (scaledPath W hc t T) := by
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (incrAfter W t) inferInstance
  have h : Measurable (incrAfter W t) := comap_measurable _
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  simp_rw [scaledPath_apply]
  have hv : Measurable fun a => WithLp.toLp 2 (fun i => incrAfter W t a i (unitNN r * (T - t))) :=
    (WithLp.measurable_toLp 2 (κ → ℝ)).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp ((measurable_pi_apply i).comp h))
  exact hv.const_smul (Real.sqrt ((T : ℝ) - t))⁻¹

lemma measurable_scaledPath_of_le (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (htT : t ≤ T) (hTs : T ≤ s) :
    Measurable[ℱ s] (scaledPath W hc t T) := by
  let _ : MeasurableSpace Ω := ℱ s
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  simp_rw [scaledPath_apply]
  have hWi : ∀ i, Measurable fun a => incrAfter W t a i (unitNN r * (T - t)) := fun i =>
    ((hW.2.2.2.1 i _).mono (ℱ.mono ((timeAt_le htT r).trans hTs)) le_rfl).sub
      ((hW.2.2.2.1 i t).mono (ℱ.mono (htT.trans hTs)) le_rfl)
  have hv : Measurable fun a => WithLp.toLp 2 (fun i => incrAfter W t a i (unitNN r * (T - t))) :=
    (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 hWi)
  exact hv.const_smul (Real.sqrt ((T : ℝ) - t))⁻¹

end QD.FollmerDrift
