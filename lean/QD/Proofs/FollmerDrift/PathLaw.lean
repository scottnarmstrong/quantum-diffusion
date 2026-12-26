module

public import QD.Proofs.FollmerDrift.Paths

/-!
# The law of the rescaled increments

The rescaled path `r ↦ (T - t)^{-1/2} (W_{t + r (T - t)} - W_t)` is a Brownian motion on `[0, 1]`
(`isBrownianMotion_scaledPath`), so its law is Wiener measure; with the increments after `T` it forms a
pair independent of `ℱ t` (`indep_pathPair`), of law Wiener measure times the law of the increments after
`T` (`map_pathPair`). The freezing identity `setLIntegral_freeze` integrates out a random element
independent of a σ-algebra on which another one is measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
open QD.FollmerDrift.Follmer (IsBrownianMotion)
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
  {W : κ → ℝ≥0 → Ω → ℝ} {hc : ∀ i ω, Continuous fun t => W i t ω} {t T : ℝ≥0}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The filtration `r ↦ ℱ (t + r (T - t))` on `[0, 1]`. -/
def scaledFiltration (ℱ : Filtration ℝ≥0 mΩ) (t T : ℝ≥0) : Filtration unitInterval mΩ where
  seq r := ℱ (timeAt t T r)
  mono' _ _ h := ℱ.mono (timeAt_mono t T h)
  le' _ := ℱ.le _

omit [Fintype κ] in
lemma measurable_eval_of_isBrownianFamily (hW : IsBrownianFamily P ℱ W) (i : κ) (s : ℝ≥0) :
    Measurable (W i s) :=
  (hW.2.2.2.1 i s).mono (ℱ.le s) le_rfl

lemma scaledPath_sub (ω : Ω) (a b : unitInterval) :
    scaledPath W hc t T ω b - scaledPath W hc t T ω a = WithLp.toLp 2 (fun i =>
      (Real.sqrt ((T : ℝ) - t))⁻¹ * (W i (timeAt t T b) ω - W i (timeAt t T a) ω)) := by
  change scaledFun W t T ω b - scaledFun W t T ω a = _
  ext i
  simp only [scaledFun, vecAt, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma isBrownianMotion_scaledPath (hW : IsBrownianFamily P ℱ W) (htT : t < T) :
    have := hW.1
    IsBrownianMotion (scaledPath W hc t T) (scaledFiltration ℱ t T) P := by
  have := hW.1
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  set c := (Real.sqrt ((T : ℝ) - t))⁻¹ with hc_def
  refine ⟨fun r => ?_, ae_of_all _ fun ω => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · let _ : MeasurableSpace Ω := ℱ (timeAt t T r)
    have hWi : ∀ i, Measurable fun ω => incrAfter W t ω i (unitNN r * (T - t)) := fun i =>
      (hW.2.2.2.1 i _).sub ((hW.2.2.2.1 i t).mono (ℱ.mono (le_timeAt t T r)) le_rfl)
    have hv : Measurable fun ω => WithLp.toLp 2 (fun i => incrAfter W t ω i (unitNN r * (T - t))) :=
      (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 hWi)
    have hm : Measurable fun ω => scaledPath W hc t T ω r := by
      simp_rw [scaledPath_apply]
      exact hv.const_smul c
    exact hm.stronglyMeasurable
  · rw [scaledPath_apply]
    ext i
    simp [incrAfter, show unitNN 0 = 0 from NNReal.eq rfl]
  · have hab' : timeAt t T a ≤ timeAt t T b := timeAt_mono t T hab
    let D : κ → Ω → ℝ := fun i ω => c * (W i (timeAt t T b) ω - W i (timeAt t T a) ω)
    have hD : ∀ i, Measurable (D i) := fun i =>
      ((measurable_eval_of_isBrownianFamily hW i _).sub
        (measurable_eval_of_isBrownianFamily hW i _)).const_mul c
    have e : (fun ω => scaledPath W hc t T ω b - scaledPath W hc t T ω a) =
        WithLp.toLp 2 ∘ fun ω i => D i ω := funext fun ω => scaledPath_sub ω a b
    have hind : iIndepFun D P := hW.2.2.1.comp
      (fun _ (p : ℝ≥0 → ℝ) => c * (p (timeAt t T b) - p (timeAt t T a)))
      (fun _ => by fun_prop)
    have hlaw : ∀ i, P.map (D i) = gaussianReal 0 (Real.toNNReal ((b : ℝ) - a)) := by
      intro i
      have hl := ((hW.2.1 i).hasLaw_sub (timeAt t T b) (timeAt t T a)).map_eq
      have hsub : Measurable (W i (timeAt t T b) - W i (timeAt t T a)) :=
        (measurable_eval_of_isBrownianFamily hW i _).sub (measurable_eval_of_isBrownianFamily hW i _)
      have hcomp : D i = (fun x => c * x) ∘ (W i (timeAt t T b) - W i (timeAt t T a)) := rfl
      have hba : ((timeAt t T a : ℝ≥0) : ℝ) ≤ timeAt t T b := NNReal.coe_le_coe.2 hab'
      have hab'' : (a : ℝ) ≤ b := hab
      rw [hcomp, ← Measure.map_map (measurable_const_mul c) hsub, hl, gaussianReal_map_const_mul,
        mul_zero]
      congr 1
      apply NNReal.eq
      rw [NNReal.coe_mul, NNReal.coe_mk, coe_nndist, Real.dist_eq]
      change c ^ 2 * |((timeAt t T b : ℝ≥0) : ℝ) - (timeAt t T a : ℝ≥0)| = _
      rw [abs_of_nonneg (sub_nonneg.2 hba), coe_timeAt htT.le, coe_timeAt htT.le,
        Real.coe_toNNReal _ (sub_nonneg.2 hab''), hc_def, inv_pow, Real.sq_sqrt hτ.le]
      field_simp
      ring
    rw [e, ← Measure.map_map (WithLp.measurable_toLp 2 (κ → ℝ)) (measurable_pi_iff.2 hD),
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hD i).aemeasurable).1 hind]
    simp_rw [hlaw]
    rfl
  · have hab' : timeAt t T a ≤ timeAt t T b := timeAt_mono t T hab
    have hI := hW.2.2.2.2 (timeAt t T a)
    change Indep (MeasurableSpace.comap (incrAfter W (timeAt t T a)) inferInstance) _ P at hI
    have hle : MeasurableSpace.comap (fun ω => scaledPath W hc t T ω b - scaledPath W hc t T ω a)
        inferInstance ≤ MeasurableSpace.comap (incrAfter W (timeAt t T a)) inferInstance := by
      rw [← measurable_iff_comap_le]
      let _ : MeasurableSpace Ω := MeasurableSpace.comap (incrAfter W (timeAt t T a)) inferInstance
      have h : Measurable (incrAfter W (timeAt t T a)) := comap_measurable _
      have e : (fun ω => scaledPath W hc t T ω b - scaledPath W hc t T ω a) = fun ω =>
          WithLp.toLp 2 (fun i => c * incrAfter W (timeAt t T a) ω i (timeAt t T b - timeAt t T a)) := by
        funext ω
        rw [scaledPath_sub]
        simp only [incrAfter, add_tsub_cancel_of_le hab']
        rfl
      rw [e]
      exact (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp h)).const_mul c)
    exact (indep_of_indep_of_le_left hI hle).symm

lemma map_scaledPath (hW : IsBrownianFamily P ℱ W) (htT : t < T) :
    P.map (scaledPath W hc t T) = wienerMeasure κ := by
  have := hW.1
  exact (isBrownianMotion_scaledPath hW htT).map_eq_wienerMeasure

omit [Fintype κ] in
lemma measurable_incrAfter (hW : IsBrownianFamily P ℱ W) (s : ℝ≥0) : Measurable (incrAfter W s) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ =>
    (measurable_eval_of_isBrownianFamily hW i _).sub (measurable_eval_of_isBrownianFamily hW i _)

lemma measurable_scaledPath (hW : IsBrownianFamily P ℱ W) (htT : t ≤ T) :
    Measurable (scaledPath W hc t T) :=
  (measurable_scaledPath_of_le hW htT le_rfl).mono (ℱ.le T) le_rfl

/-- The rescaled path on `[t, T]` and the increments after `T` are independent of `ℱ t`. -/
lemma indep_pathPair (hW : IsBrownianFamily P ℱ W) (htT : t ≤ T) :
    Indep (MeasurableSpace.comap (fun ω => (scaledPath W hc t T ω, incrAfter W T ω)) inferInstance)
      (ℱ t) P := by
  have hI := hW.2.2.2.2 t
  change Indep (MeasurableSpace.comap (incrAfter W t) inferInstance) _ P at hI
  refine indep_of_indep_of_le_left hI ?_
  rw [← measurable_iff_comap_le]
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (incrAfter W t) inferInstance
  exact (measurable_scaledPath_comap (hc := hc)).prodMk (measurable_incrAfter_comap htT)

/-- The law of the pair: Wiener measure times the law of the increments after `T`. -/
lemma map_pathPair (hW : IsBrownianFamily P ℱ W) (htT : t < T) :
    P.map (fun ω => (scaledPath W hc t T ω, incrAfter W T ω)) =
      (wienerMeasure κ).prod (P.map (incrAfter W T)) := by
  have := hW.1
  have hI := hW.2.2.2.2 T
  change Indep (MeasurableSpace.comap (incrAfter W T) inferInstance) _ P at hI
  have hind : IndepFun (scaledPath W hc t T) (incrAfter W T) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hI.symm
      (measurable_iff_comap_le.1 (measurable_scaledPath_of_le hW htT.le le_rfl))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_scaledPath hW htT.le).aemeasurable
    (measurable_incrAfter hW T).aemeasurable).1 hind, map_scaledPath hW htT]

/-- **Freezing.** If `Y` is independent of `ℱ s` and `V` is `ℱ s`-measurable, then on `G ∈ ℱ s`,
`∫⁻_G F(V, Y) dP = ∫⁻_G (∫⁻ F(V, y) d(P ∘ Y⁻¹)(y)) dP`. -/
lemma setLIntegral_freeze {𝒱 𝒴 : Type*} [MeasurableSpace 𝒱] [MeasurableSpace 𝒴] [IsProbabilityMeasure P]
    {s : ℝ≥0} {V : Ω → 𝒱} {Y : Ω → 𝒴} (hV : Measurable[ℱ s] V)
    (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) (ℱ s) P) {G : Set Ω}
    (hG : MeasurableSet[ℱ s] G) {F : 𝒱 × 𝒴 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in G, F (V ω, Y ω) ∂P = ∫⁻ ω in G, ∫⁻ y, F (V ω, y) ∂(P.map Y) ∂P := by
  let U : Ω → 𝒱 × ℝ≥0∞ := fun ω => (V ω, G.indicator (fun _ => (1 : ℝ≥0∞)) ω)
  have hU𝒢 : Measurable[ℱ s] U := hV.prodMk (measurable_const.indicator hG)
  have hU : Measurable U := hU𝒢.mono (ℱ.le s) le_rfl
  have hUY : IndepFun U Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm (measurable_iff_comap_le.1 hU𝒢)
  have hΦ : Measurable fun p : (𝒱 × ℝ≥0∞) × 𝒴 => p.1.2 * F (p.1.1, p.2) :=
    (measurable_snd.comp measurable_fst).mul (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))
  have h := lintegral_pair_of_indepFun hU hY hUY hΦ
  have hGm : MeasurableSet G := ℱ.le s _ hG
  rw [← lintegral_indicator hGm, ← lintegral_indicator hGm]
  calc ∫⁻ ω, G.indicator (fun ω => F (V ω, Y ω)) ω ∂P
      = ∫⁻ ω, (U ω, Y ω).1.2 * F ((U ω, Y ω).1.1, (U ω, Y ω).2) ∂P :=
        lintegral_congr fun ω => by by_cases hω : ω ∈ G <;> simp [U, hω]
    _ = ∫⁻ ω, ∫⁻ y, (U ω, y).1.2 * F ((U ω, y).1.1, (U ω, y).2) ∂(P.map Y) ∂P := h
    _ = ∫⁻ ω, G.indicator (fun ω => ∫⁻ y, F (V ω, y) ∂(P.map Y)) ω ∂P := by
        refine lintegral_congr fun ω => ?_
        change ∫⁻ y, G.indicator (fun _ => (1 : ℝ≥0∞)) ω * F (V ω, y) ∂(P.map Y) = _
        rw [lintegral_const_mul (f := fun y => F (V ω, y)) _ (hF.comp measurable_prodMk_left)]
        by_cases hω : ω ∈ G <;> simp [hω]

end QD.FollmerDrift
