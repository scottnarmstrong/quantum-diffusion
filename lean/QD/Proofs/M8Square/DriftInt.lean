module

public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 13.10, Step 3: integrating the upper drift up to a stop

Source: ("Thereafter integrate the upper drift of Step 1. The stopped stochastic integrals have zero
expectation"). For a nonnegative bounded process `V` with the pathwise decomposition
`V_{t ∧ ρ} = V_{s_a} + N_{t ∧ ρ} + ∫_{s_a}^{t ∧ ρ} D` (Itô's formula, `stretch_ito`), a drift bound `D_s ≤ a(s) + β(s) V_s` on
`[s_a, t ∧ ρ]` (Step 1, `drift_live`) with `a, β ≥ 0`, and a noise of zero mean (`integral_stopped_eq_zero`):
`E V_{t ∧ ρ} ≤ E V_{s_a} + ∫_{s_a}^t a + B ∫_{s_a}^t β` (`0 ≤ V ≤ K` up to `ρ`) as soon as `E[V_s; s ≤ ρ] ≤ B` on `(s_a, t]`
(`integral_stopped_le`; the `B` is the `b_*` of the absorption: only the samples not yet stopped at `s` count, so a stop patched
to `s_a` on an event of `ℱ_{s_a}` does not enlarge it). Tonelli for `∫ β V_s 1_{s ≤ ρ}`: `V` at `s_a ∨ (s ∧ ρ)` is jointly
measurable (`StopMeas`).
-/

@[expose] public section

open MeasureTheory Set Function
open scoped NNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The value of `V` at `s` on the samples not stopped before `s`, zero on the others. -/
noncomputable def liveValue (V : ℝ≥0 → Ω → ℝ) (sa : ℝ≥0) (ρ : Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ ρ ω then V (max sa (min s (ρ ω))) ω else 0

/-- The upper drift `a(s) + β(s) V_s 1_{s ≤ ρ}` at the real time `x` (`s = x⁺`). -/
noncomputable def upperDrift (V : ℝ≥0 → Ω → ℝ) (a β : ℝ≥0 → ℝ) (sa : ℝ≥0) (ρ : Ω → ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  a x.toNNReal + β x.toNNReal * liveValue V sa ρ x.toNNReal ω

lemma liveValue_of_le {V : ℝ≥0 → Ω → ℝ} {sa s : ℝ≥0} {ρ : Ω → ℝ≥0} {ω : Ω} (hs : sa ≤ s) :
    liveValue V sa ρ s ω = if s ≤ ρ ω then V s ω else 0 := by
  unfold liveValue
  split_ifs with h
  · rw [min_eq_left h, max_eq_right hs]
  · rfl

lemma measurable_liveValue {V : ℝ≥0 → Ω → ℝ} {sa : ℝ≥0} {ρ : Ω → ℝ≥0} (hρ : Measurable ρ)
    (hjoint : Measurable fun p : ℝ≥0 × Ω => V (max sa (min p.1 (ρ p.2))) p.2) :
    Measurable (uncurry (liveValue V sa ρ)) :=
  Measurable.ite (measurableSet_le measurable_fst (hρ.comp measurable_snd)) hjoint measurable_const

lemma measurable_upperDrift {V : ℝ≥0 → Ω → ℝ} {a β : ℝ≥0 → ℝ} {sa : ℝ≥0} {ρ : Ω → ℝ≥0} (ha : Measurable a)
    (hβ : Measurable β) (hρ : Measurable ρ) (hjoint : Measurable fun p : ℝ≥0 × Ω => V (max sa (min p.1 (ρ p.2))) p.2) :
    Measurable (uncurry (upperDrift V a β sa ρ)) := by
  have h1 : Measurable fun p : ℝ × Ω => p.1.toNNReal := measurable_real_toNNReal.comp measurable_fst
  exact (ha.comp h1).add ((hβ.comp h1).mul ((measurable_liveValue hρ hjoint).comp (h1.prodMk measurable_snd)))

lemma liveValue_bounds {V : ℝ≥0 → Ω → ℝ} {sa : ℝ≥0} {ρ : Ω → ℝ≥0} {K : ℝ}
    (hV : ∀ s ω, sa ≤ s → s ≤ ρ ω → 0 ≤ V s ω ∧ V s ω ≤ K) (hK : 0 ≤ K) (s : ℝ≥0) {ω : Ω} (hρ : sa ≤ ρ ω) :
    0 ≤ liveValue V sa ρ s ω ∧ liveValue V sa ρ s ω ≤ K := by
  unfold liveValue
  split_ifs
  · exact hV _ ω (le_max_left _ _) (max_le hρ (min_le_right _ _))
  · exact ⟨le_rfl, hK⟩

lemma mem_toNNReal_of_mem_Icc {sa t : ℝ≥0} {x : ℝ} (hx : x ∈ Icc (sa : ℝ) t) : sa ≤ x.toNNReal ∧ x.toNNReal ≤ t :=
  ⟨(Real.le_toNNReal_iff_coe_le (sa.2.trans hx.1)).2 hx.1, Real.toNNReal_le_iff_le_coe.2 hx.2⟩

lemma upperDrift_bounds {V : ℝ≥0 → Ω → ℝ} {a β : ℝ≥0 → ℝ} {ρ : Ω → ℝ≥0} {sa t : ℝ≥0} {K Ka Kβ : ℝ}
    (hV : ∀ s ω, sa ≤ s → s ≤ ρ ω → 0 ≤ V s ω ∧ V s ω ≤ K) (hK : 0 ≤ K)
    (haK : ∀ s, sa ≤ s → s ≤ t → 0 ≤ a s ∧ a s ≤ Ka)
    (hβK : ∀ s, sa ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ Kβ) {x : ℝ} (hx : x ∈ Icc (sa : ℝ) t) {ω : Ω} (hρ : sa ≤ ρ ω) :
    0 ≤ upperDrift V a β sa ρ x ω ∧ upperDrift V a β sa ρ x ω ≤ Ka + Kβ * K := by
  obtain ⟨h1, h2⟩ := mem_toNNReal_of_mem_Icc hx
  obtain ⟨ha0, haK'⟩ := haK _ h1 h2
  obtain ⟨hβ0, hβK'⟩ := hβK _ h1 h2
  obtain ⟨hV0, hVK⟩ := liveValue_bounds hV hK x.toNNReal hρ
  refine ⟨add_nonneg ha0 (mul_nonneg hβ0 hV0), add_le_add haK' ?_⟩
  exact mul_le_mul hβK' hVK hV0 (hβ0.trans hβK')

/-- A measurable function of `s = x⁺`, bounded on `[s_a, t]`, is integrable on `(s_a, t]`. -/
lemma integrableOn_Ioc_of_bound {g : ℝ → ℝ} {sa t : ℝ≥0} (hg : Measurable g) {K : ℝ}
    (hK : ∀ x ∈ Icc (sa : ℝ) t, |g x| ≤ K) : IntegrableOn g (Ioc (sa : ℝ) t) := by
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hg.aestronglyMeasurable K ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => (Real.norm_eq_abs _).le.trans (hK x (Ioc_subset_Icc_self hx))

/-- **One sample**: the integral of the drift up to `t ∧ ρ` is at most the integral of the upper drift up to `t`. -/
lemma timeIntegral_le_upperDrift {V D : ℝ≥0 → Ω → ℝ} {a β : ℝ≥0 → ℝ} {ρ : Ω → ℝ≥0} {sa t : ℝ≥0} {ω : Ω} {C : ℝ}
    (hst : sa ≤ t) (hρ : sa ≤ ρ ω) (hUm : Measurable (uncurry (upperDrift V a β sa ρ)))
    (hU : ∀ x ∈ Icc (sa : ℝ) t, 0 ≤ upperDrift V a β sa ρ x ω ∧ upperDrift V a β sa ρ x ω ≤ C)
    (hD : ∀ s, sa ≤ s → s ≤ min t (ρ ω) → D s ω ≤ a s + β s * V s ω)
    (hDi : IntervalIntegrable (fun x : ℝ => D x.toNNReal ω) volume sa (min t (ρ ω))) :
    timeIntegral (fun s => D s ω) sa (min t (ρ ω)) ≤ ∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω := by
  have hr : (sa : ℝ) ≤ (min t (ρ ω) : ℝ≥0) := NNReal.coe_le_coe.2 (le_min hst hρ)
  have hrt : ((min t (ρ ω) : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (min_le_left _ _)
  have hm : Measurable fun x => upperDrift V a β sa ρ x ω := hUm.comp (measurable_id.prodMk measurable_const)
  have hUi : IntervalIntegrable (fun x => upperDrift V a β sa ρ x ω) volume sa t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.2 hst)]
    refine integrableOn_Ioc_of_bound (K := C) hm fun x hx => ?_
    rw [abs_of_nonneg (hU x hx).1]
    exact (hU x hx).2
  calc timeIntegral (fun s => D s ω) sa (min t (ρ ω))
      = ∫ x in (sa : ℝ)..(min t (ρ ω) : ℝ≥0), D x.toNNReal ω := rfl
    _ ≤ ∫ x in (sa : ℝ)..(min t (ρ ω) : ℝ≥0), upperDrift V a β sa ρ x ω := by
        refine intervalIntegral.integral_mono_on hr hDi (hUi.mono_set ?_) fun x hx => ?_
        · rw [uIcc_of_le hr, uIcc_of_le (NNReal.coe_le_coe.2 hst)]
          exact Icc_subset_Icc le_rfl hrt
        · have h1 : sa ≤ x.toNNReal := (Real.le_toNNReal_iff_coe_le (sa.2.trans hx.1)).2 hx.1
          have h2 : x.toNNReal ≤ min t (ρ ω) := Real.toNNReal_le_iff_le_coe.2 hx.2
          simp only [upperDrift, liveValue_of_le h1, h2.trans (min_le_right _ _), ↓reduceIte]
          exact hD _ h1 h2
    _ ≤ ∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω :=
        intervalIntegral.integral_mono_interval le_rfl hr hrt
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => (hU x (Ioc_subset_Icc_self hx)).1)) hUi

/-- **Integrating the upper drift** (see the module docstring). -/
theorem integral_stopped_le [IsProbabilityMeasure P] {V N D : ℝ≥0 → Ω → ℝ} {a β : ℝ≥0 → ℝ} {ρ : Ω → ℝ≥0}
    {sa t : ℝ≥0} {K Ka Kβ B : ℝ} (hst : sa ≤ t) (hρ : ∀ ω, sa ≤ ρ ω) (hρm : Measurable ρ)
    (hV : ∀ s ω, sa ≤ s → s ≤ ρ ω → 0 ≤ V s ω ∧ V s ω ≤ K) (hK : 0 ≤ K)
    (ha : Measurable a) (hβ : Measurable β) (haK : ∀ s, sa ≤ s → s ≤ t → 0 ≤ a s ∧ a s ≤ Ka)
    (hβK : ∀ s, sa ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ Kβ)
    (hjoint : Measurable fun p : ℝ≥0 × Ω => V (max sa (min p.1 (ρ p.2))) p.2)
    (hdec : ∀ᵐ ω ∂P, V (min t (ρ ω)) ω =
      V sa ω + N (min t (ρ ω)) ω + timeIntegral (fun s => D s ω) sa (min t (ρ ω)))
    (hD : ∀ᵐ ω ∂P, ∀ s, sa ≤ s → s ≤ min t (ρ ω) → D s ω ≤ a s + β s * V s ω)
    (hDi : ∀ᵐ ω ∂P, IntervalIntegrable (fun x : ℝ => D x.toNNReal ω) volume sa (min t (ρ ω)))
    (hNi : Integrable (fun ω => N (min t (ρ ω)) ω) P) (hN0 : ∫ ω, N (min t (ρ ω)) ω ∂P = 0)
    (hB : ∀ s, sa < s → s ≤ t → ∫ ω, (if s ≤ ρ ω then V s ω else 0) ∂P ≤ B) :
    ∫ ω, V (min t (ρ ω)) ω ∂P ≤ ∫ ω, V sa ω ∂P + timeIntegral a sa t + B * timeIntegral β sa t := by
  have hst' : (sa : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hUm := measurable_upperDrift ha hβ hρm hjoint
  have hU := fun x (hx : x ∈ Icc (sa : ℝ) t) ω => upperDrift_bounds (ρ := ρ) hV hK haK hβK hx (hρ ω)
  have hVs : ∀ s : ℝ≥0, sa ≤ s → Measurable fun ω => V (min s (ρ ω)) ω := fun s hs => by
    have e : (fun ω => V (min s (ρ ω)) ω) = fun ω => V (max sa (min s (ρ ω))) ω :=
      funext fun ω => by rw [max_eq_right (le_min hs (hρ ω))]
    rw [e]
    exact hjoint.comp (measurable_const.prodMk measurable_id)
  have hVint : ∀ s, sa ≤ s → Integrable (fun ω => V (min s (ρ ω)) ω) P := fun s hs =>
    Integrable.of_bound (hVs s hs).aestronglyMeasurable K (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV _ ω (le_min hs (hρ ω)) (min_le_right _ _)).1]
      exact (hV _ ω (le_min hs (hρ ω)) (min_le_right _ _)).2)
  have hVsa : (fun ω => V sa ω) = fun ω => V (min sa (ρ ω)) ω := funext fun ω => by rw [min_eq_left (hρ ω)]
  have hVsai : Integrable (fun ω => V sa ω) P := by rw [hVsa]; exact hVint sa le_rfl
  -- the upper drift is integrable on `(s_a, t] × Ω`
  have hUi : Integrable (uncurry (upperDrift V a β sa ρ)) ((volume.restrict (Ioc (sa : ℝ) t)).prod P) := by
    refine Integrable.of_bound hUm.aestronglyMeasurable (Ka + Kβ * K) ?_
    rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine ae_of_all _ fun p hp => ?_
    obtain ⟨h0, h1⟩ := hU p.1 (Ioc_subset_Icc_self hp.1) p.2
    rw [Real.norm_eq_abs, uncurry_apply_pair, abs_of_nonneg h0]
    exact h1
  have hIU : Integrable (fun ω => ∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω) P := by
    simp_rw [intervalIntegral.integral_of_le hst']
    exact hUi.integral_prod_right
  have hpt : ∀ᵐ ω ∂P, V (min t (ρ ω)) ω ≤
      V sa ω + N (min t (ρ ω)) ω + ∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω := by
    filter_upwards [hdec, hD, hDi] with ω hd hDω hDiω
    rw [hd]
    exact add_le_add le_rfl (timeIntegral_le_upperDrift hst (hρ ω) hUm (fun x hx => hU x hx ω) hDω hDiω)
  -- the bounded pieces `a`, `β` on `(s_a, t]`
  have hai : IntegrableOn (fun x : ℝ => a x.toNNReal) (Ioc (sa : ℝ) t) :=
    integrableOn_Ioc_of_bound (ha.comp measurable_real_toNNReal) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_toNNReal_of_mem_Icc hx
      rw [abs_of_nonneg (haK _ h1 h2).1]
      exact (haK _ h1 h2).2
  have hβi : IntegrableOn (fun x : ℝ => β x.toNNReal) (Ioc (sa : ℝ) t) :=
    integrableOn_Ioc_of_bound (hβ.comp measurable_real_toNNReal) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_toNNReal_of_mem_Icc hx
      rw [abs_of_nonneg (hβK _ h1 h2).1]
      exact (hβK _ h1 h2).2
  have hswap : ∫ ω, (∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω) ∂P ≤
      ∫ x in Ioc (sa : ℝ) t, (a x.toNNReal + β x.toNNReal * B) := by
    simp_rw [intervalIntegral.integral_of_le hst']
    rw [← integral_integral_swap hUi]
    refine setIntegral_mono_on hUi.integral_prod_left (hai.add (hβi.mul_const B)) measurableSet_Ioc fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_toNNReal_of_mem_Icc (Ioc_subset_Icc_self hx)
    have h1' : sa < x.toNNReal := (Real.lt_toNNReal_iff_coe_lt).2 hx.1
    have hLi : Integrable (fun ω => liveValue V sa ρ x.toNNReal ω) P :=
      Integrable.of_bound ((measurable_liveValue hρm hjoint).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        K (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (liveValue_bounds hV hK _ (hρ ω)).1]
          exact (liveValue_bounds hV hK _ (hρ ω)).2)
    simp only [upperDrift]
    rw [integral_add (integrable_const _) (hLi.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul]
    simp only [liveValue_of_le h1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _ h1' h2) (hβK _ h1 h2).1)
  calc ∫ ω, V (min t (ρ ω)) ω ∂P
      ≤ ∫ ω, (V sa ω + N (min t (ρ ω)) ω + ∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω) ∂P :=
        integral_mono_ae (hVint t hst) ((hVsai.add hNi).add hIU) hpt
    _ = ∫ ω, V sa ω ∂P + ∫ ω, (∫ x in (sa : ℝ)..t, upperDrift V a β sa ρ x ω) ∂P := by
        have hVN : Integrable (fun ω => V sa ω + N (min t (ρ ω)) ω) P := hVsai.add hNi
        rw [integral_add hVN hIU, integral_add hVsai hNi, hN0, add_zero]
    _ ≤ ∫ ω, V sa ω ∂P + ∫ x in Ioc (sa : ℝ) t, (a x.toNNReal + β x.toNNReal * B) := add_le_add le_rfl hswap
    _ = ∫ ω, V sa ω ∂P + timeIntegral a sa t + B * timeIntegral β sa t := by
        rw [integral_add hai (hβi.mul_const B), integral_mul_const, timeIntegral, timeIntegral,
          intervalIntegral.integral_of_le hst', intervalIntegral.integral_of_le hst']
        ring

end QD.M8Square
