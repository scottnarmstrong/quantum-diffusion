module

public import QD.Proofs.FollmerDrift.Core

/-!
# The compensated increments under the endpoint weight

For `t < T` and a start `(x, w)`, the compensated increments after `t` of the glued path,
`Ψ(γ, z) = glue(γ, z) - ∫_t^{t + ·} b` (`compIncr`), satisfy
`∫ 1_K(x, w + √(T - t) γ₁) 1_S(Ψ(γ, z)) d(wiener ⊗ ν) = h(t, x, w) (wiener ⊗ ν)(glue ∈ S)`
(`lintegral_compIncr`): the weight is `h` times the endpoint tilt, and under the tilt
`Ψ = glue(innovation, z)` with the innovation a Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
  QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer QD.FollmerDrift.Lit.Foellmer
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] {K : Set (α × (κ → ℝ))} {T t : ℝ≥0}

/-- The endpoint weight `1_K(x, w + √(T - t) γ₁)`. -/
noncomputable def endW (K : Set (α × (κ → ℝ))) (T t : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ)
    (γ : WienerPath κ) : ℝ≥0∞ :=
  (kSet K).indicator (fun _ => (1 : ℝ≥0∞)) (x, w + Real.sqrt ((T : ℝ) - t) • γ 1)

/-- The compensated increments after `t`: `glue(γ, z) - ∫_t^{t + u} b`. -/
noncomputable def compIncr (K : Set (α × (κ → ℝ))) (T t : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ)
    (p : WienerPath κ × (κ → ℝ≥0 → ℝ)) : κ → ℝ≥0 → ℝ :=
  fun i u => glue (T - t) p.1 p.2 i u - ∫ s in (t : ℝ)..t + u, pathDrift K T t x w p.1 s i

lemma measurable_endW (hK : MeasurableSet K) :
    Measurable fun q : (α × EuclideanSpace ℝ κ) × WienerPath κ => endW K T t q.1.1 q.1.2 q.2 := by
  have h1 : Measurable fun q : (α × EuclideanSpace ℝ κ) × WienerPath κ => q.2 1 :=
    measurable_eval_one.comp measurable_snd
  exact (measurable_indicator_kSet hK).comp (measurable_fst.fst.prodMk (measurable_fst.snd.add (h1.const_smul (Real.sqrt ((T : ℝ) - t)))))

lemma measurable_pathDrift (hK : MeasurableSet K) :
    Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      pathDrift K T t q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hr : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      projI ((q.2 - t) / ((T : ℝ) - t)) :=
    continuous_projI.measurable.comp ((measurable_snd.sub_const _).div_const _)
  have hp : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      (q.1.2, projI ((q.2 - t) / ((T : ℝ) - t))) := measurable_fst.snd.prodMk hr
  have hev : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      q.1.2 (projI ((q.2 - t) / ((T : ℝ) - t))) :=
    (measurable_eval_uncurry (ι := κ)).comp hp
  have hv : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      q.1.1.2 + Real.sqrt ((T : ℝ) - t) • q.1.2 (projI ((q.2 - t) / ((T : ℝ) - t))) :=
    measurable_fst.fst.snd.add (hev.const_smul (Real.sqrt ((T : ℝ) - t)))
  have hs : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ => q.2.toNNReal :=
    measurable_real_toNNReal.comp measurable_snd
  have hall : Measurable fun q : ((α × EuclideanSpace ℝ κ) × WienerPath κ) × ℝ =>
      (q.2.toNNReal, q.1.1.1, q.1.1.2 + Real.sqrt ((T : ℝ) - t) •
        q.1.2 (projI ((q.2 - t) / ((T : ℝ) - t)))) :=
    hs.prodMk (measurable_fst.fst.fst.prodMk hv)
  exact (measurable_driftK (T := T) hK).comp hall

lemma measurable_compIncr (hK : MeasurableSet K) :
    Measurable fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) =>
      compIncr K T t q.1.1 q.1.2 q.2 := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun u => ?_
  have hg : Measurable fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) =>
      glue (T - t) q.2.1 q.2.2 i u :=
    (measurable_pi_apply u).comp ((measurable_pi_apply i).comp ((measurable_glue (T - t)).comp measurable_snd))
  have hF : Measurable fun q : ((α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ))) × ℝ =>
      pathDrift K T t q.1.1.1 q.1.1.2 q.1.2.1 q.2 i :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (κ → ℝ)).comp ((measurable_pathDrift hK).comp
      (((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd))))
  have hI := (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (t : ℝ) (t + u)))).measurable
  have e : (fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) =>
      ∫ s in (t : ℝ)..t + u, pathDrift K T t q.1.1 q.1.2 q.2.1 s i) =
      fun q => ∫ s in Set.Ioc (t : ℝ) (t + u), pathDrift K T t q.1.1 q.1.2 q.2.1 s i := by
    funext q
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right u.coe_nonneg)]
  change Measurable fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) => glue (T - t) q.2.1 q.2.2 i u -
    ∫ s in (t : ℝ)..t + u, pathDrift K T t q.1.1 q.1.2 q.2.1 s i
  have hI' : Measurable fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) =>
      ∫ s in (t : ℝ)..t + u, pathDrift K T t q.1.1 q.1.2 q.2.1 s i := by
    rw [e]
    exact hI
  exact hg.sub hI'

lemma lintegral_endW (hK : MeasurableSet K) (x : α) (w : EuclideanSpace ℝ κ) :
    ∫⁻ γ, endW K T t x w γ ∂(wienerMeasure κ) = heatK K T t x w := by
  rw [heatK, ← map_eval_one_wienerMeasure κ,
    lintegral_map (measurable_indicator_shift hK x w _) measurable_eval_one]
  rfl

omit [MeasurableSpace α] in
lemma endW_eq_mul {x : α} {w : EuclideanSpace ℝ κ} (h0 : heatK K T t x w ≠ 0)
    (γ : WienerPath κ) : endW K T t x w γ = heatK K T t x w * endDensity K T t x w (γ 1) := by
  rw [endDensity, ENNReal.mul_div_cancel h0 (heatK_ne_top _ _ _)]
  rfl

omit [MeasurableSpace α] in
lemma pathDrift_of_le {x : α} {w : EuclideanSpace ℝ κ} {γ : WienerPath κ} {s : ℝ} (hs : (T : ℝ) ≤ s) :
    pathDrift K T t x w γ s = 0 := by
  rw [pathDrift, driftK_of_le]
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (T.2.trans hs)]
  exact hs

omit [MeasurableSpace α] in
lemma integral_pathDrift_of_le (htT : t ≤ T) {x : α} {w : EuclideanSpace ℝ κ} {γ : WienerPath κ}
    {b : ℝ} (hb : (T : ℝ) ≤ b) (i : κ) :
    ∫ s in (t : ℝ)..b, pathDrift K T t x w γ s i = ∫ s in (t : ℝ)..T, pathDrift K T t x w γ s i := by
  have htT' : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 htT
  rw [intervalIntegral.integral_of_le (htT'.trans hb), intervalIntegral.integral_of_le htT']
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (Set.Ioc_subset_Ioc_right hb) (ae_of_all _ fun s hs => ?_)
  have hs' : (T : ℝ) ≤ s := by
    by_contra h
    exact hs.2 ⟨hs.1.1, (not_le.1 h).le⟩
  rw [pathDrift_of_le hs']
  rfl

/-- **Under the tilt, the compensated increments are the glued innovation path.** -/
lemma compIncr_eq_glue (hK : MeasurableSet K) (htT : t < T) {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T t x w ≠ 0) {γ : WienerPath κ}
    (hint : Integrable (driftProcess (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ))
    (z : κ → ℝ≥0 → ℝ) :
    compIncr K T t x w (γ, z) =
      glue (T - t) (innovationPath (endDensity K T t x w) (isEndpointDensity_endDensity hK h0) γ) z := by
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  have hcoe : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub htT.le
  rw [innovationPath_of_integrable _ hint]
  funext i u
  simp only [compIncr]
  by_cases hu : u ≤ T - t
  · set r : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one ((u : ℝ) / (T - t : ℝ≥0)) with hr
    have hmem : (u : ℝ) / (T - t : ℝ≥0) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hcoe]
      exact ⟨div_nonneg u.2 hτ.le, (div_le_one hτ).2 (by rw [← hcoe]; exact NNReal.coe_le_coe.2 hu)⟩
    have hrc : (r : ℝ) = u / ((T : ℝ) - t) := by
      rw [hr, Set.projIcc_of_mem _ hmem]
      change (u : ℝ) / ((T - t : ℝ≥0) : ℝ) = _
      rw [hcoe]
    have hb : (t : ℝ) + u = t + ((T : ℝ) - t) * r := by
      rw [hrc]
      field_simp
    simp only [glue, hu, ↓reduceIte]
    rw [hb, integral_pathDrift hK htT h0 hint, ← hr, compensatedPath_apply, hcoe]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    ring
  · have hb : (T : ℝ) ≤ t + u := by
      rw [not_le, ← NNReal.coe_lt_coe, hcoe] at hu
      linarith
    simp only [glue, hu, ↓reduceIte]
    have h1 : (T : ℝ) = t + ((T : ℝ) - t) * ((1 : unitInterval) : ℝ) := by
      simp
    rw [integral_pathDrift_of_le htT.le hb, h1, integral_pathDrift hK htT h0 hint, compensatedPath_apply,
      hcoe]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    ring

/-- **The tilt identity.** -/
lemma lintegral_compIncr (hK : MeasurableSet K) (htT : t < T) (x : α) (w : EuclideanSpace ℝ κ)
    {ν : Measure (κ → ℝ≥0 → ℝ)} [IsProbabilityMeasure ν] {S : Set (κ → ℝ≥0 → ℝ)} (hS : MeasurableSet S) :
    ∫⁻ p, endW K T t x w p.1 * S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t x w p)
        ∂((wienerMeasure κ).prod ν) =
      heatK K T t x w * ((wienerMeasure κ).prod ν) ((fun p => glue (T - t) p.1 p.2) ⁻¹' S) := by
  have hE : Measurable (endW K T t x w) := by
    have h1 : Measurable fun γ : WienerPath κ => ((x, w), γ) := measurable_const.prodMk measurable_id
    exact (measurable_endW hK).comp h1
  have hC : Measurable (compIncr K T t x w) := by
    have h1 : Measurable fun p : WienerPath κ × (κ → ℝ≥0 → ℝ) => ((x, w), p) :=
      measurable_const.prodMk measurable_id
    exact (measurable_compIncr hK).comp h1
  have hSi : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS
  by_cases h0 : heatK K T t x w = 0
  · rw [h0, zero_mul]
    refine le_antisymm ?_ zero_le
    calc _ ≤ ∫⁻ p, endW K T t x w p.1 ∂((wienerMeasure κ).prod ν) := by
          refine lintegral_mono fun p => ?_
          calc endW K T t x w p.1 * S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t x w p)
              ≤ endW K T t x w p.1 * 1 := by
                gcongr
                exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
            _ = endW K T t x w p.1 := mul_one _
      _ = ∫⁻ γ, endW K T t x w γ ∂(wienerMeasure κ) := by
          rw [lintegral_prod (fun p : WienerPath κ × (κ → ℝ≥0 → ℝ) => endW K T t x w p.1)
            (hE.comp measurable_fst).aemeasurable]
          simp
      _ = 0 := by rw [lintegral_endW hK, h0]
  have hf := isEndpointDensity_endDensity hK h0
  have := hf.isProbabilityMeasure_endpointTilt
  set f := endDensity K T t x w
  let H : WienerPath κ → ℝ≥0∞ := fun ξ => ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (glue (T - t) ξ z) ∂ν
  have hH : Measurable H := (hSi.comp (measurable_glue (T - t))).lintegral_prod_right'
  let H' : WienerPath κ → ℝ≥0∞ := fun γ => ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t x w (γ, z)) ∂ν
  have hH' : Measurable H' := (hSi.comp hC).lintegral_prod_right'
  have hae : ∀ᵐ γ ∂(endpointTilt κ f), H' γ = H (innovationPath f hf γ) := by
    filter_upwards [ae_memLp_two_driftProcess hf] with γ hγ
    have hint := hγ.integrable one_le_two
    simp only [H, H', compIncr_eq_glue hK htT h0 hint]
    rfl
  calc _ = ∫⁻ γ, ∫⁻ z, endW K T t x w γ * S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t x w (γ, z)) ∂ν
          ∂(wienerMeasure κ) := lintegral_prod _ ((hE.comp measurable_fst).mul (hSi.comp hC)).aemeasurable
    _ = ∫⁻ γ, heatK K T t x w * (f (γ 1) * H' γ) ∂(wienerMeasure κ) := by
        refine lintegral_congr fun γ => ?_
        rw [lintegral_const_mul (endW K T t x w γ)
          (f := fun z => S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t x w (γ, z)))
          (hSi.comp (hC.comp measurable_prodMk_left)), endW_eq_mul h0, mul_assoc]
    _ = heatK K T t x w * ∫⁻ γ, H' γ ∂(endpointTilt κ f) := by
        rw [lintegral_const_mul _ (f := fun γ : WienerPath κ => f (γ 1) * H' γ)
          (((measurable_endDensity hK t x w).comp measurable_eval_one).mul hH'),
          endpointTilt, lintegral_withDensity_eq_lintegral_mul _
            (f := fun γ : WienerPath κ => f (γ 1))
            ((measurable_endDensity hK t x w).comp measurable_eval_one) hH']
        rfl
    _ = heatK K T t x w * ∫⁻ γ, H (innovationPath f hf γ) ∂(endpointTilt κ f) := by
        rw [lintegral_congr_ae hae]
    _ = heatK K T t x w * ∫⁻ ξ, H ξ ∂(wienerMeasure κ) := by
        rw [← lintegral_map hH (measurable_innovationPath hf),
          (isBrownianMotion_innovationPath hf).map_eq_wienerMeasure]
    _ = _ := by
        rw [Measure.prod_apply ((measurable_glue (T - t)) hS)]
        congr 1
        refine lintegral_congr fun ξ => ?_
        have hm : MeasurableSet (Prod.mk ξ ⁻¹' ((fun p : WienerPath κ × (κ → ℝ≥0 → ℝ) =>
            glue (T - t) p.1 p.2) ⁻¹' S)) := measurable_prodMk_left ((measurable_glue (T - t)) hS)
        rw [← lintegral_indicator_one hm]
        rfl

end QD.FollmerDrift
