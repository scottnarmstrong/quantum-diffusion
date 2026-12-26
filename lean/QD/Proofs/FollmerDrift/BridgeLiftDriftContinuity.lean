module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.BridgeLiftDrift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint continuity of the heat drift

For an endpoint density `f` the map `(t, w) ↦ β_t(w)` is continuous on `(0, 1) × ℝ^ι`
(`continuous_heatDrift`), and so is its restriction along any continuous path
(`continuous_heatDrift_comp`). This is the input for "the drift is continuous on every path on
the interior times" of the source.

The proof writes `h_t(w)` and the Gaussian first moment in the density-ratio form
`∫ f(z) K_{t}(w, z) dγ(z)` with `K_t(w, z) = (1-t)^{-d/2} exp(|z|²/2 - |z - w|²/(2(1-t)))`
(`QD.FollmerDrift.Endpoint.heatDensity_eq_lintegral_density`), where the ratio is continuous in `(t, w)` and
`K (1 + |z - w|)` is bounded uniformly in `z` and locally uniformly in `(t, w)` (the bounds
`QD.FollmerDrift.Endpoint.gaussianRatio_exponent_le` and `QD.FollmerDrift.Endpoint.gaussianRatio_mul_norm_sq_le`), so
continuity of the parameter integrals follows from dominated convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint Filter Topology
open scoped NNReal ENNReal

namespace QD.FollmerDrift.BridgeLift

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

/-- The Gaussian density ratio `p_v(z - w) / p_1(z) = v^{-d/2} exp(|z|²/2 - |z - w|²/(2v))`; a
private device that is only used for `v = 1 - t > 0`. -/
private noncomputable def kern (v : ℝ) (w z : EuclideanSpace ℝ ι) : ℝ :=
  (Real.sqrt v)⁻¹ ^ Fintype.card ι * Real.exp (‖z‖ ^ 2 / 2 - ‖z - w‖ ^ 2 / (2 * v))

private theorem kern_nonneg (v : ℝ) (w z : EuclideanSpace ℝ ι) : 0 ≤ kern v w z := by
  unfold kern; positivity

private theorem measurable_kern (v : ℝ) (w : EuclideanSpace ℝ ι) : Measurable (kern v w) := by
  unfold kern
  have h1 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z‖) := measurable_norm
  have h2 : Measurable (fun z : EuclideanSpace ℝ ι => ‖z - w‖) := (measurable_id.sub_const w).norm
  exact measurable_const.mul (Real.measurable_exp.comp
    ((h1.pow_const 2 |>.div_const 2).sub ((h2.pow_const 2).div_const _)))

/-- The real heat density is the integral of `f` against the density ratio. -/
private theorem toReal_heatDensity_eq (hf : IsEndpointDensity f) {t : unitInterval}
    (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    (heatDensity f t w).toReal =
      ∫ z, kern (1 - (t : ℝ)) w z * (f z).toReal ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [heatDensity_eq_lintegral_density hf.measurable h1 w]
  change (∫⁻ z, ENNReal.ofReal (kern (1 - (t : ℝ)) w z) * f z
    ∂(stdGaussian (EuclideanSpace ℝ ι))).toReal = _
  have hm : Measurable (fun z : EuclideanSpace ℝ ι =>
      ENNReal.ofReal (kern (1 - (t : ℝ)) w z) * f z) :=
    (ENNReal.measurable_ofReal.comp (measurable_kern _ w)).mul hf.measurable
  have hlt : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ ι)),
      ENNReal.ofReal (kern (1 - (t : ℝ)) w z) * f z < ∞ := by
    filter_upwards [hf.ae_lt_top] with z hz
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz
  rw [← integral_toReal hm.aemeasurable hlt]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (kern_nonneg _ _ _)]

private theorem map_add_gaussianVec_eq_withDensity_kern {v : ℝ≥0} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ ι) :
    (gaussianVec ι v).map (fun z => w + z) = (stdGaussian (EuclideanSpace ℝ ι)).withDensity
      (fun z => ENNReal.ofReal (kern v w z)) :=
  map_add_gaussianVec_eq_withDensity v hv w

/-- Change of variables from `gaussianVec` to the standard Gaussian. -/
private theorem integral_gaussianVec_add_eq {v : ℝ≥0} (hv : v ≠ 0) (w : EuclideanSpace ℝ ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : EuclideanSpace ℝ ι → F}
    (hφ : StronglyMeasurable φ) :
    ∫ x, φ (w + x) ∂gaussianVec ι v =
      ∫ z, kern v w z • φ z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [← integral_map (φ := fun z => w + z) (measurable_const_add w).aemeasurable
    hφ.aestronglyMeasurable, map_add_gaussianVec_eq_withDensity_kern hv w,
    integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (kern v w z))
      (ENNReal.measurable_ofReal.comp (measurable_kern v w))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, kern_nonneg]

/-- The first Gaussian moment in density-ratio form. -/
private theorem integral_heatGradient_eq (hf : Measurable f) {t : unitInterval}
    (h1 : (t : ℝ) < 1) (w : EuclideanSpace ℝ ι) :
    ∫ x, (f (w + x)).toReal • x ∂(gaussianVec ι (Real.toNNReal (1 - (t : ℝ)))) =
      ∫ z, (kern (1 - (t : ℝ)) w z * (f z).toReal) • (z - w)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hv : Real.toNNReal (1 - (t : ℝ)) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hφ : StronglyMeasurable (fun y : EuclideanSpace ℝ ι => (f y).toReal • (y - w)) :=
    ((ENNReal.measurable_toReal.comp hf).smul (measurable_id.sub_const w)).stronglyMeasurable
  have h := integral_gaussianVec_add_eq hv w hφ
  simp only [add_sub_cancel_left, Real.coe_toNNReal _ (sub_nonneg.2 t.2.2), smul_smul] at h
  simpa [Real.coe_toNNReal _ (sub_nonneg.2 t.2.2)] using h

/-- Uniform bound for the density ratio: for `a ≤ t ≤ b < 1`, `‖w‖ ≤ R`,
`K (1 + |z - w|)` is bounded independently of `z`. -/
private theorem kern_mul_le {a b R t : ℝ} (ha : 0 < a) (hb : b < 1) (hat : a ≤ t) (htb : t ≤ b)
    {w : EuclideanSpace ℝ ι} (hw : ‖w‖ ≤ R) (z : EuclideanSpace ℝ ι) :
    kern (1 - t) w z * (1 + ‖z - w‖) ≤
      (Real.sqrt (1 - b))⁻¹ ^ Fintype.card ι * Real.exp (R ^ 2 / (2 * a)) *
        (2 + 4 / a + 2 * (1 / a) ^ 2 * R ^ 2) := by
  have ht0 : 0 < t := ha.trans_le hat
  have hv : 0 < 1 - t := by linarith
  have hb0 : 0 < 1 - b := by linarith
  have hvt : (1 - t) + t = 1 := by ring
  have hK0 := kern_nonneg (ι := ι) (1 - t) w z
  have h1 : kern (1 - t) w z ≤
      (Real.sqrt (1 - t))⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) := by
    unfold kern
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (gaussianRatio_exponent_le hv ht0 hvt z w))
      (by positivity)
  have h2 : kern (1 - t) w z * ‖z - w‖ ^ 2 ≤
      (Real.sqrt (1 - t))⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) *
        (2 * (2 * (1 - t) / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2) :=
    gaussianRatio_mul_norm_sq_le hv ht0 hvt z w
  set n := ‖z - w‖ with hn
  have hn1 : 1 + n ≤ 2 + n ^ 2 := by nlinarith [sq_nonneg (n - 1 / 2)]
  set A := (Real.sqrt (1 - t))⁻¹ ^ Fintype.card ι * Real.exp (‖w‖ ^ 2 / (2 * t)) with hA
  set Q := 2 * (2 * (1 - t) / t) + 2 * (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 with hQ
  have hR : 0 ≤ R := (norm_nonneg w).trans hw
  have hc : (Real.sqrt (1 - t))⁻¹ ^ Fintype.card ι ≤ (Real.sqrt (1 - b))⁻¹ ^ Fintype.card ι :=
    pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (Real.sqrt_pos.2 hb0) (Real.sqrt_le_sqrt (by linarith))) _
  have he : Real.exp (‖w‖ ^ 2 / (2 * t)) ≤ Real.exp (R ^ 2 / (2 * a)) := by
    refine Real.exp_le_exp.2 ?_
    have h3 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    calc ‖w‖ ^ 2 / (2 * t) ≤ R ^ 2 / (2 * t) := by gcongr
      _ ≤ R ^ 2 / (2 * a) := by gcongr
  have hA' : A ≤ (Real.sqrt (1 - b))⁻¹ ^ Fintype.card ι * Real.exp (R ^ 2 / (2 * a)) :=
    mul_le_mul hc he (Real.exp_pos _).le (by positivity)
  have hv1 : (1 - t) / t ≤ 1 / a := by
    rw [div_le_div_iff₀ ht0 ha]; nlinarith
  have hq1 : 2 * (2 * (1 - t) / t) ≤ 4 / a := by
    have : 2 * (2 * (1 - t) / t) = 4 * ((1 - t) / t) := by ring
    rw [this]
    calc 4 * ((1 - t) / t) ≤ 4 * (1 / a) := by gcongr
      _ = 4 / a := by ring
  have hq2 : (t⁻¹ - 1) ^ 2 ≤ (1 / a) ^ 2 := by
    have hi : t⁻¹ ≤ 1 / a := by rw [one_div]; exact inv_anti₀ ha hat
    have h0 : 0 ≤ t⁻¹ - 1 := by
      have : 1 ≤ t⁻¹ := by rw [one_le_inv₀ ht0]; linarith
      linarith
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hq3 : (t⁻¹ - 1) ^ 2 * ‖w‖ ^ 2 ≤ (1 / a) ^ 2 * R ^ 2 :=
    mul_le_mul hq2 (pow_le_pow_left₀ (norm_nonneg w) hw 2) (by positivity) (by positivity)
  have hQ' : 2 + Q ≤ 2 + 4 / a + 2 * (1 / a) ^ 2 * R ^ 2 := by
    rw [hQ]; nlinarith
  calc kern (1 - t) w z * (1 + n) ≤ kern (1 - t) w z * (2 + n ^ 2) :=
        mul_le_mul_of_nonneg_left hn1 hK0
    _ = 2 * kern (1 - t) w z + kern (1 - t) w z * n ^ 2 := by ring
    _ ≤ 2 * A + A * Q := add_le_add (by linarith) h2
    _ = A * (2 + Q) := by ring
    _ ≤ _ := mul_le_mul hA' hQ' (by rw [hQ]; positivity) (by positivity)

/-- The density ratio is continuous in `(t, w)` at times `t < 1`. -/
private theorem continuousAt_kern {p₀ : unitInterval × EuclideanSpace ℝ ι} (h1 : (p₀.1 : ℝ) < 1)
    (z : EuclideanSpace ℝ ι) :
    ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι => kern (1 - (p.1 : ℝ)) p.2 z) p₀ := by
  have hv : 0 < 1 - (p₀.1 : ℝ) := by linarith
  unfold kern
  have hc : ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι => 1 - (p.1 : ℝ)) p₀ := by
    fun_prop
  have hs : ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι =>
      Real.sqrt (1 - (p.1 : ℝ))) p₀ := hc.sqrt
  have hs0 : Real.sqrt (1 - (p₀.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hn : Continuous (fun p : unitInterval × EuclideanSpace ℝ ι => ‖z - p.2‖ ^ 2) := by
    fun_prop
  refine ((hs.inv₀ hs0).pow _).mul (Real.continuous_exp.continuousAt.comp ?_)
  exact continuousAt_const.sub (hn.continuousAt.div (continuousAt_const.mul hc)
    (mul_pos two_pos hv).ne')

/-- A bound for the density ratio, uniform in `z` and locally uniform in `(t, w)` at interior
times. -/
private theorem exists_bound_kern {p₀ : unitInterval × EuclideanSpace ℝ ι}
    (h0 : 0 < (p₀.1 : ℝ)) (h1 : (p₀.1 : ℝ) < 1) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ z : EuclideanSpace ℝ ι,
      kern (1 - (p.1 : ℝ)) p.2 z * (1 + ‖z - p.2‖) ≤ C := by
  set a : ℝ := (p₀.1 : ℝ) / 2 with ha
  set b : ℝ := ((p₀.1 : ℝ) + 1) / 2 with hb
  set R : ℝ := ‖p₀.2‖ + 1 with hR
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb1 : b < 1 := by rw [hb]; linarith
  refine ⟨(Real.sqrt (1 - b))⁻¹ ^ Fintype.card ι * Real.exp (R ^ 2 / (2 * a)) *
    (2 + 4 / a + 2 * (1 / a) ^ 2 * R ^ 2), ?_⟩
  have hcont : Continuous (fun p : unitInterval × EuclideanSpace ℝ ι => (p.1 : ℝ)) := by
    fun_prop
  have e1 : ∀ᶠ p in 𝓝 p₀, a < (p.1 : ℝ) :=
    hcont.continuousAt.eventually (lt_mem_nhds (by rw [ha]; linarith))
  have e2 : ∀ᶠ p in 𝓝 p₀, (p.1 : ℝ) < b :=
    hcont.continuousAt.eventually (gt_mem_nhds (by rw [hb]; linarith))
  have e3 : ∀ᶠ p in 𝓝 p₀, ‖p.2‖ < R :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (show ‖p₀.2‖ < R by rw [hR]; linarith))
  filter_upwards [e1, e2, e3] with p hp1 hp2 hp3 z
  exact kern_mul_le ha0 hb1 hp1.le hp2.le hp3.le z

/-- Continuity of `(t, w) ↦ P_{1-t} f (w)` at interior times (real values). -/
private theorem continuousAt_heatDensity_toReal (hf : IsEndpointDensity f)
    {p₀ : unitInterval × EuclideanSpace ℝ ι} (h0 : 0 < (p₀.1 : ℝ)) (h1 : (p₀.1 : ℝ) < 1) :
    ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι =>
      ∫ z, kern (1 - (p.1 : ℝ)) p.2 z * (f z).toReal ∂(stdGaussian (EuclideanSpace ℝ ι))) p₀ := by
  obtain ⟨C, hC⟩ := exists_bound_kern h0 h1
  have hfi : Integrable (fun z => (f z).toReal) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
      (lintegral_ne_top_of_isEndpointDensity hf)
  refine continuousAt_of_dominated (bound := fun z => C * (f z).toReal) ?_ ?_
    (hfi.const_mul C) ?_
  · exact Eventually.of_forall fun p => ((measurable_kern _ _).mul
      (ENNReal.measurable_toReal.comp hf.measurable)).aestronglyMeasurable
  · filter_upwards [hC] with p hp
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (kern_nonneg _ _ _) ENNReal.toReal_nonneg)]
    have h2 := hp z
    have h3 := kern_nonneg (ι := ι) (1 - (p.1 : ℝ)) p.2 z
    have hk : kern (1 - (p.1 : ℝ)) p.2 z ≤ C := by nlinarith [norm_nonneg (z - p.2)]
    exact mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg
  · exact ae_of_all _ fun z => (continuousAt_kern h1 z).mul continuousAt_const

/-- Continuity of the Gaussian first moment `(t, w) ↦ ∫ f(z) K (z - w) dγ(z)` at interior times. -/
private theorem continuousAt_heatGradient (hf : IsEndpointDensity f)
    {p₀ : unitInterval × EuclideanSpace ℝ ι} (h0 : 0 < (p₀.1 : ℝ)) (h1 : (p₀.1 : ℝ) < 1) :
    ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι =>
      ∫ z, (kern (1 - (p.1 : ℝ)) p.2 z * (f z).toReal) • (z - p.2)
        ∂(stdGaussian (EuclideanSpace ℝ ι))) p₀ := by
  obtain ⟨C, hC⟩ := exists_bound_kern h0 h1
  have hfi : Integrable (fun z => (f z).toReal) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
      (lintegral_ne_top_of_isEndpointDensity hf)
  refine continuousAt_of_dominated (bound := fun z => C * (f z).toReal) ?_ ?_
    (hfi.const_mul C) ?_
  · exact Eventually.of_forall fun p => (((measurable_kern _ _).mul
      (ENNReal.measurable_toReal.comp hf.measurable)).smul
        (measurable_id.sub_const _)).aestronglyMeasurable
  · filter_upwards [hC] with p hp
    refine ae_of_all _ fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (kern_nonneg _ _ _) ENNReal.toReal_nonneg)]
    have h2 := hp z
    have h3 := kern_nonneg (ι := ι) (1 - (p.1 : ℝ)) p.2 z
    have h4 : kern (1 - (p.1 : ℝ)) p.2 z * ‖z - p.2‖ ≤ C := by
      nlinarith [norm_nonneg (z - p.2)]
    calc kern (1 - (p.1 : ℝ)) p.2 z * (f z).toReal * ‖z - p.2‖ =
        (kern (1 - (p.1 : ℝ)) p.2 z * ‖z - p.2‖) * (f z).toReal := by ring
      _ ≤ C * (f z).toReal := mul_le_mul_of_nonneg_right h4 ENNReal.toReal_nonneg
  · refine ae_of_all _ fun z => ?_
    exact ((continuousAt_kern h1 z).mul continuousAt_const).smul
      (continuousAt_const.sub continuous_snd.continuousAt)

/-- **Joint continuity of the heat drift** `(t, w) ↦ ∇ log h_t (w)` on `(0, 1) × ℝ^ι`. -/
theorem continuous_heatDrift (hf : IsEndpointDensity f) :
    Continuous (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      heatDrift f hf p.1 p.1.2 p.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨h0, h1⟩ := mem_unitInterval_Ioo_iff.1 q.1.2
  set p₀ : unitInterval × EuclideanSpace ℝ ι := ((q.1 : unitInterval), q.2) with hp₀
  have hval : Continuous (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      ((p.1 : unitInterval), p.2)) := by fun_prop
  set H : unitInterval × EuclideanSpace ℝ ι → ℝ := fun p =>
    ∫ z, kern (1 - (p.1 : ℝ)) p.2 z * (f z).toReal ∂(stdGaussian (EuclideanSpace ℝ ι)) with hH
  set G : unitInterval × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p =>
    ∫ z, (kern (1 - (p.1 : ℝ)) p.2 z * (f z).toReal) • (z - p.2)
      ∂(stdGaussian (EuclideanSpace ℝ ι)) with hG
  have hHp : H p₀ ≠ 0 := by
    have := toReal_heatDensity_pos hf q.1.2 q.2
    rw [toReal_heatDensity_eq hf h1] at this
    exact this.ne'
  have hcH : ContinuousAt H p₀ := continuousAt_heatDensity_toReal hf h0 h1
  have hcG : ContinuousAt G p₀ := continuousAt_heatGradient hf h0 h1
  have hc1 : ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι => (1 - (p.1 : ℝ))⁻¹) p₀ := by
    refine ContinuousAt.inv₀ (by fun_prop) (by simp [hp₀]; linarith)
  have key : ContinuousAt (fun p : unitInterval × EuclideanSpace ℝ ι =>
      (H p)⁻¹ • ((1 - (p.1 : ℝ))⁻¹ • G p)) p₀ :=
    (hcH.inv₀ hHp).smul (hc1.smul hcG)
  have heq : (fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι =>
      heatDrift f hf p.1 p.1.2 p.2) = fun p =>
        (H ((p.1 : unitInterval), p.2))⁻¹ •
          ((1 - ((p.1 : unitInterval) : ℝ))⁻¹ • G ((p.1 : unitInterval), p.2)) := by
    funext p
    obtain ⟨_, hp1⟩ := mem_unitInterval_Ioo_iff.1 p.1.2
    rw [heatDrift, toReal_heatDensity_eq hf hp1, integral_heatGradient_eq hf.measurable hp1]
  rw [heq]
  exact ContinuousAt.comp (x := q)
    (f := fun p : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι => ((p.1 : unitInterval), p.2))
    key hval.continuousAt

/-- **The drift is continuous along every continuous path on the interior times.** -/
theorem continuous_heatDrift_comp (hf : IsEndpointDensity f) (w : WienerPath ι) :
    Continuous (fun t : Set.Ioo (0 : unitInterval) 1 => heatDrift f hf t t.2 (w t)) := by
  have h : Continuous (fun t : Set.Ioo (0 : unitInterval) 1 =>
      ((t, w t) : Set.Ioo (0 : unitInterval) 1 × EuclideanSpace ℝ ι)) :=
    Continuous.prodMk continuous_id (w.continuous.comp continuous_subtype_val)
  have := (continuous_heatDrift (ι := ι) hf).comp h
  exact this

end QD.FollmerDrift.BridgeLift
