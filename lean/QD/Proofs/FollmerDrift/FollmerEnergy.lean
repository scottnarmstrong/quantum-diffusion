module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerEnergyBounded
public import QD.Proofs.FollmerDrift.FollmerTruncation
public import QD.Proofs.FollmerDrift.FollmerEnergyApprox
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Energy identity for finite-entropy endpoint densities

Dominated cutoff approximation gives the finite-window identity. Conditional Jensen and
Fatou identify the terminal limit.

## Main results

* `lintegral_klFun_heatDensity_le_klDiv`: the Jensen bound at each time.
* `tendsto_lintegral_klFun_heatDensity`: terminal convergence of the entropy.
* `lintegral_lintegral_sq_driftProcess_eq_two_mul_klDiv`: energy `2 KL` at finite entropy.
* `lintegral_lintegral_sq_driftProcess_lt_top`: the energy is finite.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open QD.FollmerDrift.Endpoint QD.FollmerDrift.Wiener QD.FollmerDrift.BridgeLift
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


private theorem measurable_toReal_heatDensity_eval {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : Measurable f) (t : unitInterval) :
    Measurable (fun w : (WienerPath ι) => (heatDensity f t (w t)).toReal) :=
  ((measurable_heatDensity_right hf t).comp (continuous_eval_const t).measurable).ennreal_toReal

private theorem klDiv_eq_lintegral_endpoint_klFun {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) :
    klDiv ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) (stdGaussian (EuclideanSpace ℝ ι)) =
      ∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (f (w 1)).toReal) ∂wienerMeasure ι := by
  have hm : Measurable (fun z : (EuclideanSpace ℝ ι) => ENNReal.ofReal (klFun (f z).toReal)) :=
    (continuous_klFun.measurable.comp hf.measurable.ennreal_toReal).ennreal_ofReal
  rw [← lintegral_map hm measurable_eval_one, map_eval_one_wienerMeasure,
    klDiv_withDensity_eq_lintegral_klFun hf.measurable (lintegral_ne_top_of_isEndpointDensity hf)]

/-- Conditional Jensen bounds the relative entropy of the time-`t` density process by
the endpoint relative entropy. -/
theorem lintegral_klFun_heatDensity_le_klDiv {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) :
    (∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity f t (w t)).toReal) ∂wienerMeasure ι) ≤
      klDiv ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) (stdGaussian (EuclideanSpace ℝ ι)) := by
  let W := wienerMeasure ι
  let X := fun w : (WienerPath ι) => (f (w 1)).toReal
  let H := fun w : (WienerPath ι) => (heatDensity f t (w t)).toReal
  have hfm : Measurable (fun w : (WienerPath ι) => f (w 1)) := hf.measurable.comp measurable_eval_one
  have hi : Integrable X W :=
    integrable_toReal_of_lintegral_ne_top hfm.aemeasurable (by
      rw [lintegral_eval_one_wienerMeasure hf.measurable, hf.lintegral_eq_one]
      exact ENNReal.one_ne_top)
  have hki : Integrable (klFun ∘ X) W := by
    have hm : Measurable (fun w => ENNReal.ofReal (klFun (X w))) :=
      (continuous_klFun.measurable.comp hfm.ennreal_toReal).ennreal_ofReal
    have hfin : (∫⁻ w, ENNReal.ofReal (klFun (X w)) ∂W) ≠ ⊤ :=
      klDiv_eq_lintegral_endpoint_klFun hf ▸ hf.klDiv_ne_top
    have h0 (w : (WienerPath ι)) : 0 ≤ klFun (X w) := klFun_nonneg ENNReal.toReal_nonneg
    change Integrable (fun w => klFun (X w)) W
    simpa only [ENNReal.toReal_ofReal (h0 _), Function.comp_apply] using
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hJ := convexOn_klFun.map_condExp_le ((wienerFiltration ι).le t)
    continuous_klFun.continuousOn.lowerSemicontinuousOn (ae_of_all W fun _ => ENNReal.toReal_nonneg)
    isClosed_Ici hi hki
  have hJ' : ∀ᵐ w ∂W, klFun (H w) ≤ (condExp (wienerFiltration ι t) W (klFun ∘ X)) w := by
    filter_upwards [hJ, condExp_endpoint_eq_heatDensity hf.measurable
      (lintegral_ne_top_of_isEndpointDensity hf) t] with w h wEq
    change klFun ((condExp (wienerFiltration ι t) W (X)) w) ≤ _ at h
    rw [wEq] at h
    exact h
  have hH0 (w : (WienerPath ι)) : 0 ≤ klFun (H w) := klFun_nonneg ENNReal.toReal_nonneg
  have hHi : Integrable (fun w => klFun (H w)) W :=
    integrable_condExp.mono' (continuous_klFun.measurable.comp
      (measurable_toReal_heatDensity_eval hf.measurable t)).aestronglyMeasurable
      (hJ'.mono fun w h => (Real.norm_of_nonneg (hH0 w)).symm ▸ h)
  rw [klDiv_eq_lintegral_endpoint_klFun hf,
    ← ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)]
  change _ ≤ ∫⁻ w, ENNReal.ofReal ((klFun ∘ X) w) ∂W
  rw [← ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ fun _ =>
    klFun_nonneg ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_condExp ((wienerFiltration ι).le t) (f := klFun ∘ X) (μ := W)]
  exact integral_mono_ae hHi integrable_condExp hJ'

/-- The relative entropies of the preterminal density process converge to the endpoint
relative entropy even for an unbounded finite-entropy density. -/
theorem tendsto_lintegral_klFun_heatDensity {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    {seq : ℕ → unitInterval} (hmono : Monotone seq) (hlim : Tendsto seq atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity f (seq n)
      (w (seq n))).toReal) ∂wienerMeasure ι) atTop
      (𝓝 (klDiv ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) (stdGaussian (EuclideanSpace ℝ ι)))) := by
  let W := wienerMeasure ι
  let F := fun n (w : (WienerPath ι)) => ENNReal.ofReal (klFun (heatDensity f (seq n) (w (seq n))).toReal)
  let F₁ := fun w : (WienerPath ι) => ENNReal.ofReal (klFun (f (w 1)).toReal)
  have hm (n : ℕ) : Measurable (F n) :=
    (continuous_klFun.measurable.comp
      (measurable_toReal_heatDensity_eval hf.measurable (seq n))).ennreal_ofReal
  have hae : ∀ᵐ w ∂W, F₁ w = liminf (fun n => F n w) atTop := by
    filter_upwards [ae_tendsto_toReal_heatDensity_eval hf.measurable
      (lintegral_ne_top_of_isEndpointDensity hf) hmono hlim] with w hw
    have h := (ENNReal.continuous_ofReal.comp continuous_klFun).continuousAt.tendsto.comp hw
    exact h.liminf_eq.symm
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ isBounded_le_of_top isBounded_ge_of_bot
  · rw [klDiv_eq_lintegral_endpoint_klFun hf, lintegral_congr_ae hae]
    exact lintegral_liminf_le hm
  · exact limsup_le_of_le isCobounded_le_of_bot
      (.of_forall fun n => lintegral_klFun_heatDensity_le_klDiv hf (seq n))

private theorem integrable_heatDensity_eval {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) : Integrable (fun w : (WienerPath ι) => (heatDensity f t (w t)).toReal)
      (wienerMeasure ι) := by
  have hm : Measurable (fun w : (WienerPath ι) => heatDensity f t (w t)) :=
    (measurable_heatDensity_right hf.measurable t).comp (continuous_eval_const t).measurable
  refine integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_
  rw [lintegral_heatDensity_eval hf.measurable, hf.lintegral_eq_one]
  exact ENNReal.one_ne_top

private theorem integrable_klFun_heatDensity_eval {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f)
    (t : unitInterval) :
    Integrable (fun w : (WienerPath ι) => klFun (heatDensity f t (w t)).toReal) (wienerMeasure ι) := by
  have hm : Measurable (fun w : (WienerPath ι) => ENNReal.ofReal (klFun (heatDensity f t (w t)).toReal)) :=
    (continuous_klFun.measurable.comp
      (measurable_toReal_heatDensity_eval hf.measurable t)).ennreal_ofReal
  have hfin := ne_top_of_le_ne_top hf.klDiv_ne_top (lintegral_klFun_heatDensity_le_klDiv hf t)
  simpa only [ENNReal.toReal_ofReal (klFun_nonneg ENNReal.toReal_nonneg)] using
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin

private theorem lintegral_klFun_heatDensity_eq_ofReal_integral_mul_log
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) (t : unitInterval) :
    (∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity f t (w t)).toReal) ∂wienerMeasure ι) =
      ENNReal.ofReal (∫ w : (WienerPath ι), let y := (heatDensity f t (w t)).toReal
        y * Real.log y ∂wienerMeasure ι) := by
  let H := fun w : (WienerPath ι) => (heatDensity f t (w t)).toReal
  let W := wienerMeasure ι
  have hi := integrable_heatDensity_eval hf t
  have hk := integrable_klFun_heatDensity_eval hf t
  have hm : Measurable (fun w : (WienerPath ι) => heatDensity f t (w t)) :=
    (measurable_heatDensity_right hf.measurable t).comp (continuous_eval_const t).measurable
  have hn : (∫⁻ w : (WienerPath ι), heatDensity f t (w t) ∂W) ≠ ⊤ := by
    rw [lintegral_heatDensity_eval hf.measurable, hf.lintegral_eq_one]
    exact ENNReal.one_ne_top
  have hMass : (∫ w, H w ∂W) = 1 := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hn), lintegral_heatDensity_eval hf.measurable,
      hf.lintegral_eq_one, ENNReal.toReal_one]
  have hlog : Integrable (fun w => H w * Real.log (H w)) W := by
    convert (hk.sub (integrable_const 1)).add hi using 1
    funext w
    simp only [Pi.add_apply, Pi.sub_apply, klFun_apply, H]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ fun _ =>
    klFun_nonneg ENNReal.toReal_nonneg)]
  congr 1
  change (∫ w, klFun (H w) ∂W) = ∫ w, H w * Real.log (H w) ∂W
  simp_rw [klFun_apply]
  change (∫ w, (((fun w : (WienerPath ι) => H w * Real.log (H w)) + fun _ => (1 : ℝ)) :
    (WienerPath ι) → ℝ) w - H w ∂W) = _
  rw [integral_sub (hlog.add (integrable_const 1)) hi]
  simp only [Pi.add_apply]
  rw [integral_add hlog (integrable_const 1), hMass]
  simp [W]

private theorem klFun_mul_const {D y : ℝ} (hD : 0 < D) (hy : 0 ≤ y) :
    klFun (D * y) = D * klFun y + (D * Real.log D) * y + (1 - D) := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, mul_zero, klFun_zero]
    ring
  · simp only [klFun_apply, Real.log_mul hD.ne' h.ne']
    ring

private theorem heatDensity_le_mul_of_le {f g : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞}
    (hg : ∀ z, g z ≤ C * f z) (t : unitInterval) (w : (EuclideanSpace ℝ ι)) :
    heatDensity g t w ≤ C * heatDensity f t w := by
  unfold heatDensity
  have hm : Measurable (fun z : (EuclideanSpace ℝ ι) => f (w + z)) := hf.comp (measurable_const_add w)
  rw [← lintegral_const_mul _ hm]
  exact lintegral_mono fun z => hg (w + z)

/-- At each interior time, dominated endpoint approximations converge in the entropy
of their density processes. -/
theorem tendsto_lintegral_klFun_heatDensity_of_dominated
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    Tendsto (fun n => ∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity (g n) t (w t)).toReal)
      ∂wienerMeasure ι) atTop
      (𝓝 (∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity f t (w t)).toReal)
        ∂wienerMeasure ι)) := by
  let H := fun w : (WienerPath ι) => (heatDensity f t (w t)).toReal
  let D := max 1 C.toReal
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hi := integrable_heatDensity_eval hf t
  have hk := integrable_klFun_heatDensity_eval hf t
  have hiD : Integrable (fun w => 1 + klFun (D * H w)) (wienerMeasure ι) := by
    have heq (w : (WienerPath ι)) := klFun_mul_const hD (show 0 ≤ H w from ENNReal.toReal_nonneg)
    simp_rw [heq]
    exact (integrable_const 1).add
      (((hk.const_mul D).add (hi.const_mul (D * Real.log D))).add (integrable_const (1 - D)))
  refine tendsto_lintegral_of_dominated_convergence (fun w => ENNReal.ofReal (1 + klFun (D * H w)))
    (fun n => (continuous_klFun.measurable.comp
      (measurable_toReal_heatDensity_eval (hg n).measurable t)).ennreal_ofReal)
    ?_ ((lintegral_ofReal_ne_top_iff_integrable hiD.aestronglyMeasurable
      (ae_of_all _ fun w => add_nonneg zero_le_one
        (klFun_nonneg (mul_nonneg hD.le (show 0 ≤ H w from ENNReal.toReal_nonneg))))).2 hiD) ?_
  · intro n
    refine ae_of_all _ fun w => ENNReal.ofReal_le_ofReal ?_
    have hH (w : (WienerPath ι)) : 0 ≤ H w := ENNReal.toReal_nonneg
    have hbound : (heatDensity (g n) t (w t)).toReal ≤ D * H w := by
      have he := heatDensity_le_mul_of_le hf.measurable (hDom n) t (w t)
      have he' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hC (heatDensity_ne_top hf ht (w t))) he
      rw [ENNReal.toReal_mul] at he'
      exact he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hH w))
    refine (convexOn_klFun.le_max_of_mem_Icc (x := 0) (y := D * H w) (z := _) (by simp)
      (mul_nonneg hD.le (hH w)) ⟨ENNReal.toReal_nonneg, hbound⟩).trans ?_
    rw [klFun_zero]
    exact max_le (le_add_of_nonneg_right (klFun_nonneg (mul_nonneg hD.le (hH w))))
      (le_add_of_nonneg_left zero_le_one)
  · refine ae_of_all _ fun w => ?_
    exact (ENNReal.continuous_ofReal.comp continuous_klFun).continuousAt.tendsto.comp
      (tendsto_toReal_heatDensity_and_heatDrift hf hg hC hDom hlim ht (w t)).1

/-- For an arbitrary endpoint density of finite relative entropy, the drift energy
through a preterminal cutoff is twice the relative entropy of the density process there. -/
theorem lintegral_lintegral_sq_driftProcess_Iic_eq_lintegral_klFun
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) {T : unitInterval}
    (hT' : (T : ℝ) < 1) :
    (∫⁻ w : (WienerPath ι), ∫⁻ t in Iic T, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
      ∂volume ∂endpointTilt ι f) =
      2 * ∫⁻ w : (WienerPath ι), ENNReal.ofReal (klFun (heatDensity f T (w T)).toReal) ∂wienerMeasure ι := by
  by_cases hzero : T = 0
  · subst T
    have hvol : (volume : Measure unitInterval).restrict (Iic 0) = 0 := by
      apply Measure.restrict_eq_zero.mpr
      rw [unitInterval.volume_Iic]
      exact ENNReal.ofReal_zero
    simp only [hvol, lintegral_zero_measure, lintegral_zero]
    have he : (∫⁻ w : (WienerPath ι),
        ENNReal.ofReal (klFun (heatDensity f 0 (w 0)).toReal) ∂wienerMeasure ι) = 0 := by
      rw [← lintegral_zero]
      refine lintegral_congr_ae ?_
      filter_upwards [hf.ae_heatDensity_zero_eval] with w hw
      rw [hw, ENNReal.toReal_one, klFun_one, ENNReal.ofReal_zero]
    rw [he, mul_zero]
  have hT : T ∈ Ioo (0 : unitInterval) 1 := ⟨
    lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hzero), hT'⟩
  obtain ⟨g, C, hC, hg, hbound, hDom, hlim⟩ := exists_bounded_endpointDensity_approx hf
  have hE := tendsto_lintegral_lintegral_sq_driftProcess_Iic_of_dominated hf hg hC hDom hlim hT'
  have hJ := ENNReal.Tendsto.const_mul
    (tendsto_lintegral_klFun_heatDensity_of_dominated hf hg hC hDom hlim hT)
    (a := 2) (.inr (by simp))
  refine tendsto_nhds_unique hE (hJ.congr fun n => ?_)
  obtain ⟨B, hB⟩ := hbound n
  rw [lintegral_lintegral_sq_driftProcess_Iic_eq_entropy_of_bounded (hg n) hB hT',
    lintegral_klFun_heatDensity_eq_ofReal_integral_mul_log (hg n) T,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- The mean energy of the endpoint heat drift is twice the relative entropy of the
endpoint law, for every finite-entropy endpoint density. -/
theorem lintegral_lintegral_sq_driftProcess_eq_two_mul_klDiv
    {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) :
    (∫⁻ w : (WienerPath ι), ∫⁻ t, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2)
      ∂volume ∂endpointTilt ι f) = 2 * klDiv ((stdGaussian (EuclideanSpace ℝ ι)).withDensity f) (stdGaussian (EuclideanSpace ℝ ι)) := by
  obtain ⟨seq, hmono, hmem, hlim⟩ := exists_strictMono_tendsto_one_unitInterval
  have hE := tendsto_lintegral_lintegral_sq_driftProcess_Iic hf hmono.monotone hlim
  have hJ := ENNReal.Tendsto.const_mul
    (tendsto_lintegral_klFun_heatDensity hf hmono.monotone hlim) (a := 2) (.inr (by simp))
  exact tendsto_nhds_unique hE (hJ.congr fun n =>
    (lintegral_lintegral_sq_driftProcess_Iic_eq_lintegral_klFun hf (hmem n).2).symm)

/-- Finite endpoint relative entropy gives finite expected drift energy on the full interval. -/
theorem lintegral_lintegral_sq_driftProcess_lt_top {f : (EuclideanSpace ℝ ι) → ℝ≥0∞}
    (hf : IsEndpointDensity f) :
    (∫⁻ w : (WienerPath ι), ∫⁻ t, ENNReal.ofReal (‖driftProcess f hf w t‖ ^ 2) ∂volume
      ∂endpointTilt ι f) < ⊤ := by
  rw [lintegral_lintegral_sq_driftProcess_eq_two_mul_klDiv hf]
  exact ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr hf.klDiv_ne_top)

end QD.FollmerDrift.Follmer
