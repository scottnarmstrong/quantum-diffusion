module

public import QD.Defs.M2.ItoIntegral
public import QD.Lib.TimeIntegral
public import QD.Proofs.FollmerDrift.Tilt

/-!
# The increments of the compensated family on the conditioning event

`β_i(s, ω) = b_i(s, X, W_s)` (`betaK`), `Ŵ = W - ∫ β` (`hatW`), `A = {(X, W_T) ∈ K}` (`setA`). If `β` is
locally integrable almost surely on `A`, then for every `t`, `G ∈ ℱ t` and measurable `S`,
`P(G ∩ A ∩ {Δ_t Ŵ ∈ S}) = P(G ∩ A) P(Δ_t W ∈ S)` (`measure_inter_incrAfter_hatW`): for `t < T` by freezing
`(X, W_t)` and the tilt identity, for `t ≥ T` since then `Δ_t Ŵ = Δ_t W`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener
open scoped NNReal ENNReal

namespace QD.FollmerDrift

variable {Ω : Type} {α κ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [Fintype κ]

/-- The drift `β_i(s, ω) = b_i(s, X(ω), W_s(ω))`. -/
noncomputable def betaK (K : Set (α × (κ → ℝ))) (T : ℝ≥0) (X : Ω → α) (W : κ → ℝ≥0 → Ω → ℝ) (i : κ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  driftK K T s (X ω) (vecAt W s ω) i

/-- The compensated family `Ŵ_i(t) = W_i(t) - ∫_0^t β_i`. -/
noncomputable def hatW (K : Set (α × (κ → ℝ))) (T : ℝ≥0) (X : Ω → α) (W : κ → ℝ≥0 → Ω → ℝ) (i : κ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  W i t ω - timeIntegral (fun s => betaK K T X W i s ω) 0 t

/-- The conditioning event `A = {(X, W_T) ∈ K}`. -/
def setA (K : Set (α × (κ → ℝ))) (T : ℝ≥0) (X : Ω → α) (W : κ → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | (X ω, fun i => W i T ω) ∈ K}

variable {K : Set (α × (κ → ℝ))} {T t : ℝ≥0} {X : Ω → α} {W : κ → ℝ≥0 → Ω → ℝ}
  {hc : ∀ i ω, Continuous fun t => W i t ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Local integrability of the drift along `ω`. -/
def LocInt (K : Set (α × (κ → ℝ))) (T : ℝ≥0) (X : Ω → α) (W : κ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ i (b : ℝ), IntervalIntegrable (fun s : ℝ => betaK K T X W i s.toNNReal ω) volume 0 b

omit [MeasurableSpace α] in
lemma incrAfter_hatW {ω : Ω} (hω : LocInt K T X W ω) (i : κ) (u : ℝ≥0) :
    incrAfter (hatW K T X W) t ω i u =
      incrAfter W t ω i u - ∫ s in (t : ℝ)..t + u, betaK K T X W i s.toNNReal ω := by
  simp only [incrAfter, hatW, timeIntegral, NNReal.coe_zero, NNReal.coe_add]
  have h := intervalIntegral.integral_interval_sub_left (hω i ((t : ℝ) + u)) (hω i t)
  rw [← h]
  ring

omit [MeasurableSpace α] in
lemma betaK_of_le {i : κ} {s : ℝ} (hs : (T : ℝ) ≤ s) (ω : Ω) : betaK K T X W i s.toNNReal ω = 0 := by
  rw [betaK, driftK_of_le]
  · rfl
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (T.2.trans hs)]
  exact hs

omit [MeasurableSpace α] in
lemma betaK_eq_pathDrift (htT : t < T) (ω : Ω) (i : κ) {s : ℝ} (hs : (t : ℝ) ≤ s) :
    betaK K T X W i s.toNNReal ω =
      pathDrift K T t (X ω) (vecAt W t ω) (scaledPath W hc t T ω) s i := by
  by_cases hsT : (T : ℝ) ≤ s
  · rw [betaK_of_le hsT, pathDrift, driftK_of_le]
    · rfl
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (T.2.trans hsT)]
    exact hsT
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  have hmem : (s - t) / ((T : ℝ) - t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hs) hτ.le, (div_le_one hτ).2 (by linarith)⟩
  set r := projI ((s - t) / ((T : ℝ) - t)) with hr
  have hrc : (r : ℝ) = (s - t) / ((T : ℝ) - t) := coe_projI_of_mem hmem
  have hts : timeAt t T r = s.toNNReal := by
    apply NNReal.eq
    rw [coe_timeAt htT.le, hrc, Real.coe_toNNReal _ ((t.2).trans hs)]
    field_simp
    ring
  have hγ : vecAt W t ω + Real.sqrt ((T : ℝ) - t) • scaledPath W hc t T ω r = vecAt W s.toNNReal ω := by
    change vecAt W t ω + Real.sqrt ((T : ℝ) - t) • scaledFun W t T ω r = _
    rw [scaledFun, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hτ).ne', one_smul, hts]
    abel
  rw [pathDrift, ← hr, hγ]
  rfl

omit [MeasurableSpace α] in
/-- The pathwise identity: on `A` with local integrability, the compensated increments after `t < T` are
`compIncr` at the frozen start and the rescaled path. -/
lemma incrAfter_hatW_eq_compIncr (htT : t < T) {ω : Ω} (hω : LocInt K T X W ω) :
    incrAfter (hatW K T X W) t ω =
      compIncr K T t (X ω) (vecAt W t ω) (scaledPath W hc t T ω, incrAfter W T ω) := by
  funext i u
  rw [incrAfter_hatW hω, incrAfter_eq_glue (hc := hc) htT, compIncr]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le (le_add_of_nonneg_right u.coe_nonneg)] at hs
  exact betaK_eq_pathDrift (hc := hc) htT ω i hs.1

omit [MeasurableSpace α] in
lemma setA_eq_endW (htT : t < T) (ω : Ω) :
    (setA K T X W).indicator (fun _ => (1 : ℝ≥0∞)) ω =
      endW K T t (X ω) (vecAt W t ω) (scaledPath W hc t T ω) := by
  have hτ : (0 : ℝ) < (T : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 htT)
  have h1 : vecAt W t ω + Real.sqrt ((T : ℝ) - t) • scaledPath W hc t T ω 1 = vecAt W T ω := by
    change vecAt W t ω + Real.sqrt ((T : ℝ) - t) • scaledFun W t T ω 1 = _
    rw [scaledFun, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hτ).ne', one_smul, timeAt_one htT.le]
    abel
  rw [endW, h1]
  rfl

omit [MeasurableSpace α] in
lemma incrAfter_hatW_of_le (hTt : T ≤ t) {ω : Ω} (hω : LocInt K T X W ω) :
    incrAfter (hatW K T X W) t ω = incrAfter W t ω := by
  funext i u
  rw [incrAfter_hatW hω]
  have h0 : ∫ s in (t : ℝ)..t + u, betaK K T X W i s.toNNReal ω = 0 := by
    rw [← intervalIntegral.integral_zero (a := (t : ℝ)) (b := t + u) (μ := volume)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (le_add_of_nonneg_right u.coe_nonneg)] at hs
    exact betaK_of_le ((NNReal.coe_le_coe.2 hTt).trans hs.1) ω
  rw [h0, sub_zero]

omit [Fintype κ] in
lemma measurableSet_setA (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W) (hX : Measurable[ℱ 0] X)
    {s : ℝ≥0} (hTs : T ≤ s) : MeasurableSet[ℱ s] (setA K T X W) := by
  let _ : MeasurableSpace Ω := ℱ s
  have hX' : Measurable X := hX.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl
  have hWT : Measurable fun ω i => W i T ω :=
    measurable_pi_iff.2 fun i => (hW.2.2.2.1 i T).mono (ℱ.mono hTs) le_rfl
  exact (hX'.prodMk hWT) hK

omit [Fintype κ] in
lemma measurable_vecAt (hW : IsBrownianFamily P ℱ W) (s : ℝ≥0) : Measurable[ℱ s] (vecAt W s) := by
  let _ : MeasurableSpace Ω := ℱ s
  exact (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 fun i => hW.2.2.2.1 i s)

lemma isStronglyProgressive_betaK (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (i : κ) :
    IsStronglyProgressive ℱ (betaK K T X W i) := by
  intro s
  have hWp : ∀ j, IsStronglyProgressive ℱ (W j) := fun j =>
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hW.2.2.2.1 j t).stronglyMeasurable) (hc j)
  let _ : MeasurableSpace Ω := ℱ s
  have hv : Measurable fun p : Set.Iic s × Ω => vecAt W p.1 p.2 :=
    (WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.2 fun j => (hWp j s).measurable)
  have hx : Measurable fun p : Set.Iic s × Ω => X p.2 :=
    (hX.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl).comp measurable_snd
  have hs : Measurable fun p : Set.Iic s × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  have hall := (measurable_driftK (T := T) hK).comp (hs.prodMk (hx.prodMk hv))
  exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (κ → ℝ))).comp hall).stronglyMeasurable

lemma measurable_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (i : κ) (s : ℝ≥0) :
    Measurable[ℱ s] (hatW K T X W i s) :=
  (hW.2.2.2.1 i s).sub
    (QD.Lib.TimeIntegral.stronglyAdapted_timeIntegral (isStronglyProgressive_betaK hK hW hc hX i) s).measurable

lemma measurable_incrAfter_hatW (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (t : ℝ≥0) :
    Measurable (incrAfter (hatW K T X W) t) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ =>
    ((measurable_hatW hK hW hc hX i _).mono (ℱ.le _) le_rfl).sub
      ((measurable_hatW hK hW hc hX i _).mono (ℱ.le _) le_rfl)

/-- **The increments after `t < T`.** -/
lemma measure_inter_incrAfter_hatW_of_lt (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X)
    (hint : ∀ᵐ ω ∂P, ω ∈ setA K T X W → LocInt K T X W ω) (htT : t < T)
    {G : Set Ω} (hG : MeasurableSet[ℱ t] G) {S : Set (κ → ℝ≥0 → ℝ)} (hS : MeasurableSet S) :
    P (G ∩ setA K T X W ∩ incrAfter (hatW K T X W) t ⁻¹' S) =
      P.map (incrAfter W t) S * ∫⁻ ω in G, heatK K T t (X ω) (vecAt W t ω) ∂P := by
  have := hW.1
  let V : Ω → α × EuclideanSpace ℝ κ := fun ω => (X ω, vecAt W t ω)
  let Y : Ω → WienerPath κ × (κ → ℝ≥0 → ℝ) := fun ω => (scaledPath W hc t T ω, incrAfter W T ω)
  have hV : Measurable[ℱ t] V := (hX.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl).prodMk (measurable_vecAt hW t)
  have hY : Measurable Y := (measurable_scaledPath hW htT.le).prodMk (measurable_incrAfter hW T)
  let F : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) → ℝ≥0∞ := fun q =>
    endW K T t q.1.1 q.1.2 q.2.1 * S.indicator (fun _ => (1 : ℝ≥0∞)) (compIncr K T t q.1.1 q.1.2 q.2)
  have hF : Measurable F :=
    ((measurable_endW hK).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_const.indicator hS).comp (measurable_compIncr hK))
  have hGm : MeasurableSet G := ℱ.le t _ hG
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  have hIm : MeasurableSet (incrAfter (hatW K T X W) t ⁻¹' S) :=
    measurable_incrAfter_hatW hK hW hc hX t hS
  have hlaw : (P.map Y).map (fun p => glue (T - t) p.1 p.2) = P.map (incrAfter W t) := by
    rw [Measure.map_map (measurable_glue (T - t)) hY]
    congr 1
    funext ω
    exact (incrAfter_eq_glue (hc := hc) htT ω).symm
  calc P (G ∩ setA K T X W ∩ incrAfter (hatW K T X W) t ⁻¹' S)
      = ∫⁻ ω in G, F (V ω, Y ω) ∂P := by
        rw [Set.inter_assoc, Set.inter_comm, ← Measure.restrict_apply' hGm, ← lintegral_indicator_one (hAm.inter hIm)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hint] with ω hω
        by_cases hA : ω ∈ setA K T X W
        · have h1 := setA_eq_endW (K := K) (X := X) (hc := hc) htT ω
          rw [Set.indicator_of_mem hA] at h1
          simp only [F, V, Y, ← h1, one_mul, ← incrAfter_hatW_eq_compIncr htT (hω hA)]
          by_cases hs : incrAfter (hatW K T X W) t ω ∈ S
          · simp [hA, hs]
          · simp [hs]
        · have h1 := setA_eq_endW (K := K) (X := X) (hc := hc) htT ω
          rw [Set.indicator_of_notMem hA] at h1
          simp only [F, V, Y, ← h1, zero_mul]
          exact Set.indicator_of_notMem (fun h => hA h.1) _
    _ = ∫⁻ ω in G, ∫⁻ y, F (V ω, y) ∂(P.map Y) ∂P :=
        setLIntegral_freeze hV hY (indep_pathPair hW htT.le) hG hF
    _ = ∫⁻ ω in G, heatK K T t (X ω) (vecAt W t ω) *
          ((wienerMeasure κ).prod (P.map (incrAfter W T))) ((fun p => glue (T - t) p.1 p.2) ⁻¹' S) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [map_pathPair hW htT]
        exact lintegral_compIncr hK htT (X ω) (vecAt W t ω) hS
    _ = _ := by
        have hh : Measurable fun ω => heatK K T t (X ω) (vecAt W t ω) :=
          (measurable_heatK (T := T) hK).comp ((measurable_const (a := t)).prodMk (hV.mono (ℱ.le t) le_rfl))
        rw [lintegral_mul_const _ hh, mul_comm, ← map_pathPair hW htT, ← hlaw,
          Measure.map_apply (measurable_glue (T - t)) hS]

end QD.FollmerDrift
