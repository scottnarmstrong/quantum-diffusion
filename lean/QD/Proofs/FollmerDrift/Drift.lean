module

public import QD.Proofs.FollmerDrift.BridgeLiftDrift
public import QD.Proofs.FollmerDrift.TransportEntropy

/-!
# The Föllmer drift of an endpoint event

For a horizon `T` and a measurable `K ⊆ α × ℝ^κ`: the heat extension
`h(s, x, v) = 𝔼 1_K(x, v + √(T - s) G)` (`G` standard Gaussian), the drift
`b(s, x, v) = h⁻¹ (T - s)^{-1/2} 𝔼 [1_K(x, v + √(T - s) G) G]` (`= ∇_v log h`), set to `0` from `T`
on, and the endpoint density `f = 1_K(x, w + √(T - t) ·) / h(t, x, w)` of the increments over
`[t, T]` conditioned on the event. After rescaling `[t, T]` to `[0, 1]`, the heat density and the heat
drift of `f` (`QD.FollmerDrift.Endpoint.heatDensity`, `QD.FollmerDrift.BridgeLift.heatDrift`) are `h / h(t, x, w)`
and `√(T - t) b` (`heatDensity_endDensity`, `heatDrift_endDensity`); `f` has relative entropy
`log (1 / h(t, x, w))` (`klDiv_endDensity`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
  QD.FollmerDrift.BridgeLift
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ]

/-- `K ⊆ α × (κ → ℝ)` read as a subset of `α × ℝ^κ`. -/
def kSet (K : Set (α × (κ → ℝ))) : Set (α × EuclideanSpace ℝ κ) :=
  {p | (p.1, WithLp.ofLp p.2) ∈ K}

omit [Fintype κ] in
lemma measurableSet_kSet {K : Set (α × (κ → ℝ))} (hK : MeasurableSet K) : MeasurableSet (kSet K) :=
  (measurable_fst.prodMk ((WithLp.measurable_ofLp 2 (κ → ℝ)).comp measurable_snd)) hK

/-- The heat extension `h(s, x, v) = 𝔼 1_K(x, v + √(T - s) G)` of the indicator of `K`. -/
noncomputable def heatK (K : Set (α × (κ → ℝ))) (T s : ℝ≥0) (x : α) (v : EuclideanSpace ℝ κ) : ℝ≥0∞ :=
  ∫⁻ e, (kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, v + Real.sqrt ((T : ℝ) - s) • e)
    ∂(stdGaussian (EuclideanSpace ℝ κ))

/-- The Föllmer drift `b(s, x, v) = ∇_v log h(s, x, v)` for `s < T`, in Gaussian form, and `0` from `T` on. -/
noncomputable def driftK (K : Set (α × (κ → ℝ))) (T s : ℝ≥0) (x : α) (v : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  if s < T then ((heatK K T s x v).toReal)⁻¹ • ((Real.sqrt ((T : ℝ) - s))⁻¹ •
    ∫ e, ((kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, v + Real.sqrt ((T : ℝ) - s) • e)).toReal • e
      ∂(stdGaussian (EuclideanSpace ℝ κ)))
  else 0

/-- The endpoint density over `[t, T]` from `(x, w)`: `e ↦ 1_K(x, w + √(T - t) e) / h(t, x, w)`. -/
noncomputable def endDensity (K : Set (α × (κ → ℝ))) (T t : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ)
    (e : EuclideanSpace ℝ κ) : ℝ≥0∞ :=
  (kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, w + Real.sqrt ((T : ℝ) - t) • e) / heatK K T t x w

/-- A point of `[0, 1]` as a nonnegative real. -/
def unitNN (r : unitInterval) : ℝ≥0 := ⟨r, r.2.1⟩

@[simp] lemma coe_unitNN (r : unitInterval) : ((unitNN r : ℝ≥0) : ℝ) = r := rfl

lemma continuous_unitNN : Continuous unitNN :=
  continuous_subtype_val.subtype_mk _

/-- The time `t + r (T - t)` of `[t, T]` at the rescaled time `r ∈ [0, 1]`. -/
def timeAt (t T : ℝ≥0) (r : unitInterval) : ℝ≥0 := t + unitNN r * (T - t)

lemma coe_timeAt {t T : ℝ≥0} (htT : t ≤ T) (r : unitInterval) :
    ((timeAt t T r : ℝ≥0) : ℝ) = t + r * ((T : ℝ) - t) := by
  simp [timeAt, NNReal.coe_sub htT]

variable {K : Set (α × (κ → ℝ))} {T : ℝ≥0}

lemma lintegral_div_const_of_measurable {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → ℝ≥0∞}
    (hf : Measurable f) (c : ℝ≥0∞) : ∫⁻ y, f y / c ∂μ = (∫⁻ y, f y ∂μ) / c := by
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ hf

omit [Fintype κ] in
lemma measurable_indicator_kSet (hK : MeasurableSet K) :
    Measurable ((kSet K).indicator (fun _ => (1 : ℝ≥0∞))) :=
  measurable_const.indicator (measurableSet_kSet hK)

lemma measurable_indicator_shift (hK : MeasurableSet K) (x : α) (w : EuclideanSpace ℝ κ) (c : ℝ) :
    Measurable fun e : EuclideanSpace ℝ κ => (kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, w + c • e) :=
  (measurable_indicator_kSet hK).comp
    (measurable_const.prodMk (continuous_const.add (continuous_const_smul _)).measurable)

/-- Joint measurability of `(s, x, v, e) ↦ 1_K(x, v + √(T - s) e)`. -/
lemma measurable_heatK_integrand (hK : MeasurableSet K) :
    Measurable fun q : (ℝ≥0 × α × EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ =>
      (kSet K).indicator (fun _ => (1 : ℝ≥0∞))
        (q.1.2.1, q.1.2.2 + Real.sqrt ((T : ℝ) - q.1.1) • q.2) := by
  refine (measurable_indicator_kSet hK).comp ?_
  refine (measurable_fst.comp measurable_snd |>.comp measurable_fst).prodMk ?_
  refine (measurable_snd.comp (measurable_snd.comp measurable_fst)).add ?_
  have hc : Measurable fun q : (ℝ≥0 × α × EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ =>
      Real.sqrt ((T : ℝ) - q.1.1) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  exact hc.smul measurable_snd

lemma measurable_heatK (hK : MeasurableSet K) :
    Measurable fun p : ℝ≥0 × α × EuclideanSpace ℝ κ => heatK K T p.1 p.2.1 p.2.2 :=
  (measurable_heatK_integrand hK).lintegral_prod_right'

lemma measurable_driftK (hK : MeasurableSet K) :
    Measurable fun p : ℝ≥0 × α × EuclideanSpace ℝ κ => driftK K T p.1 p.2.1 p.2.2 := by
  have hI : Measurable fun p : ℝ≥0 × α × EuclideanSpace ℝ κ =>
      ∫ e, ((kSet K).indicator (fun _ => (1 : ℝ≥0∞))
        (p.2.1, p.2.2 + Real.sqrt ((T : ℝ) - p.1) • e)).toReal • e
          ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    have hF : StronglyMeasurable fun q : (ℝ≥0 × α × EuclideanSpace ℝ κ) × EuclideanSpace ℝ κ =>
        ((kSet K).indicator (fun _ => (1 : ℝ≥0∞))
          (q.1.2.1, q.1.2.2 + Real.sqrt ((T : ℝ) - q.1.1) • q.2)).toReal • q.2 :=
      ((ENNReal.measurable_toReal.comp (measurable_heatK_integrand hK)).smul
        measurable_snd).stronglyMeasurable
    exact hF.integral_prod_right'.measurable
  have hs : Measurable fun p : ℝ≥0 × α × EuclideanSpace ℝ κ => (Real.sqrt ((T : ℝ) - p.1))⁻¹ :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.sub
      (measurable_subtype_coe.comp measurable_fst))).inv
  have hh := (ENNReal.measurable_toReal.comp (measurable_heatK (T := T) hK)).inv
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) (hh.smul (hs.smul hI))
    measurable_const

omit [MeasurableSpace α] in
lemma driftK_of_le {s : ℝ≥0} (hs : T ≤ s) (x : α) (v : EuclideanSpace ℝ κ) : driftK K T s x v = 0 := by
  simp [driftK, not_lt.2 hs]

omit [MeasurableSpace α] in
lemma heatK_le_one (s : ℝ≥0) (x : α) (v : EuclideanSpace ℝ κ) : heatK K T s x v ≤ 1 := by
  refine (lintegral_mono fun e => ?_).trans_eq (by simp : ∫⁻ _, (1 : ℝ≥0∞)
    ∂(stdGaussian (EuclideanSpace ℝ κ)) = 1)
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

omit [MeasurableSpace α] in
lemma heatK_ne_top (s : ℝ≥0) (x : α) (v : EuclideanSpace ℝ κ) : heatK K T s x v ≠ ∞ :=
  ((heatK_le_one s x v).trans_lt ENNReal.one_lt_top).ne

lemma measurable_endDensity (hK : MeasurableSet K) (t : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ) :
    Measurable (endDensity K T t x w) := by
  refine Measurable.div_const ((measurable_indicator_kSet hK).comp ?_) _
  exact measurable_const.prodMk (continuous_const.add (continuous_const_smul _)).measurable

lemma lintegral_endDensity (hK : MeasurableSet K) {t : ℝ≥0} {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) :
    ∫⁻ e, endDensity K T t x w e ∂(stdGaussian (EuclideanSpace ℝ κ)) = 1 := by
  unfold endDensity
  rw [lintegral_div_const_of_measurable (measurable_indicator_shift hK x w _)]
  exact ENNReal.div_self h0 (heatK_ne_top t x w)

/-- The endpoint density has relative entropy `log (1 / h(t, x, w))`. -/
lemma klDiv_endDensity (hK : MeasurableSet K) {t : ℝ≥0} {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) :
    klDiv ((stdGaussian (EuclideanSpace ℝ κ)).withDensity (endDensity K T t x w))
      (stdGaussian (EuclideanSpace ℝ κ)) = ENNReal.ofReal (-Real.log (heatK K T t x w).toReal) := by
  set γ := stdGaussian (EuclideanSpace ℝ κ)
  set f := endDensity K T t x w
  set h := heatK K T t x w
  have hf := measurable_endDensity (T := T) hK t x w
  have : IsProbabilityMeasure (γ.withDensity f) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact lintegral_endDensity hK h0⟩
  have hac : γ.withDensity f ≪ γ := withDensity_absolutelyContinuous γ f
  have hval : ∀ᵐ e ∂γ.withDensity f, f e = h⁻¹ := by
    rw [ae_withDensity_iff hf]
    refine ae_of_all _ fun e he => ?_
    by_cases hm : (x, w + Real.sqrt ((T : ℝ) - t) • e) ∈ kSet K
    · simp only [f, endDensity, Set.indicator_of_mem hm, one_div, h]
    · exact absurd (by simp only [endDensity, Set.indicator_of_notMem hm, ENNReal.zero_div]) he
  have hllr : llr (γ.withDensity f) γ =ᵐ[γ.withDensity f] fun _ => -Real.log h.toReal := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_withDensity γ hf), hval] with e h1 h2
    rw [llr, h1, show endDensity K T t x w e = h⁻¹ from h2, ENNReal.toReal_inv, Real.log_inv]
  have hint : Integrable (llr (γ.withDensity f) γ) (γ.withDensity f) :=
    (integrable_congr hllr).2 (integrable_const _)
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr]
  simp

lemma isEndpointDensity_endDensity (hK : MeasurableSet K) {t : ℝ≥0} {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) : IsEndpointDensity (endDensity K T t x w) where
  measurable := measurable_endDensity hK t x w
  lintegral_eq_one := lintegral_endDensity hK h0
  klDiv_ne_top := by rw [klDiv_endDensity hK h0]; exact ENNReal.ofReal_ne_top

/-- `√(T - t) √(1 - r) = √(T - (t + r (T - t)))`. -/
lemma sqrt_mul_sqrt_timeAt {t : ℝ≥0} (htT : t ≤ T) (r : unitInterval) :
    Real.sqrt ((T : ℝ) - t) * Real.sqrt (1 - (r : ℝ)) = Real.sqrt ((T : ℝ) - timeAt t T r) := by
  rw [← Real.sqrt_mul (sub_nonneg.2 (NNReal.coe_le_coe.2 htT)), coe_timeAt htT]
  congr 1
  ring

/-- **Heat density of the endpoint density:** `h_r^f(y) = h(t + r (T - t), x, w + √(T - t) y) / h(t, x, w)`. -/
lemma heatDensity_endDensity (hK : MeasurableSet K) {t : ℝ≥0} (htT : t ≤ T) (x : α)
    (w : EuclideanSpace ℝ κ) (r : unitInterval) (y : EuclideanSpace ℝ κ) :
    heatDensity (endDensity K T t x w) r y =
      heatK K T (timeAt t T r) x (w + Real.sqrt ((T : ℝ) - t) • y) / heatK K T t x w := by
  rw [heatDensity_eq_lintegral_stdGaussian (measurable_endDensity hK t x w), heatK,
    ← lintegral_div_const_of_measurable (measurable_indicator_shift hK x _ _)]
  refine lintegral_congr fun e => ?_
  simp only [endDensity, smul_add, smul_smul, ← sqrt_mul_sqrt_timeAt htT r, add_assoc]

/-- **Heat drift of the endpoint density:** `β_r^f(y) = √(T - t) b(t + r (T - t), x, w + √(T - t) y)`. -/
lemma heatDrift_endDensity (hK : MeasurableSet K) {t : ℝ≥0} (htT : t < T) {x : α}
    {w : EuclideanSpace ℝ κ} (h0 : heatK K T t x w ≠ 0) {r : unitInterval}
    (hr : r ∈ Set.Ioo (0 : unitInterval) 1) (y : EuclideanSpace ℝ κ) :
    heatDrift (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) r hr y =
      Real.sqrt ((T : ℝ) - t) • driftK K T (timeAt t T r) x (w + Real.sqrt ((T : ℝ) - t) • y) := by
  obtain ⟨hr0, hr1⟩ := mem_unitInterval_Ioo_iff.1 hr
  have hτ : 0 < Real.sqrt ((T : ℝ) - t) := Real.sqrt_pos.2 (sub_pos.2 (NNReal.coe_lt_coe.2 htT))
  have hρ : 0 < Real.sqrt (1 - (r : ℝ)) := Real.sqrt_pos.2 (sub_pos.2 hr1)
  have hs : timeAt t T r < T := by
    rw [← NNReal.coe_lt_coe, coe_timeAt htT.le]
    have : (r : ℝ) * ((T : ℝ) - t) < 1 * ((T : ℝ) - t) :=
      mul_lt_mul_of_pos_right hr1 (sub_pos.2 (NNReal.coe_lt_coe.2 htT))
    linarith
  have hh : (heatK K T t x w).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, heatK_ne_top t x w⟩
  have hint : ∫ g, (endDensity K T t x w (y + Real.sqrt (1 - (r : ℝ)) • g)).toReal • g
        ∂(stdGaussian (EuclideanSpace ℝ κ)) = ((heatK K T t x w).toReal)⁻¹ •
      ∫ g, ((kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, w + Real.sqrt ((T : ℝ) - t) • y +
        (Real.sqrt ((T : ℝ) - t) * Real.sqrt (1 - (r : ℝ))) • g)).toReal • g
          ∂(stdGaussian (EuclideanSpace ℝ κ)) := by
    rw [← integral_smul]
    congr 1
    funext g
    rw [endDensity, ENNReal.toReal_div, smul_smul, div_eq_inv_mul, smul_add, smul_smul, add_assoc]
  rw [heatDrift_eq_stdGaussian_form, heatDensity_endDensity hK htT.le, driftK,
    ite_eq_left_of_eq_true _ _ (eq_true hs), ← sqrt_mul_sqrt_timeAt htT.le r, hint, ENNReal.toReal_div]
  simp only [smul_smul]
  congr 1
  field_simp

end QD.FollmerDrift
