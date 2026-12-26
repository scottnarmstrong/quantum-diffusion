module

public import QD.Proofs.FollmerDrift.Increments
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Integral

/-!
# The energy of the drift on the conditioning event

For `T > 0`: `∫_A ∫_0^T |β|² dP = ∫ 2 negMulLog(h(0, X, W_0)) dP` (`setLIntegral_energy`), with
`P(A) = ∫ h(0, X, W_0) dP` (`measure_setA`); by Jensen (concavity of `negMulLog`) the conditional
energy is at most `2 log (1 / P(A))` (`energy_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint
  QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer QD.FollmerDrift.Lit.Foellmer
open scoped NNReal ENNReal

namespace QD.FollmerDrift

/-- Scaling `[0, T]` to `[0, 1]` in a lower integral. -/
lemma setLIntegral_Ioc_scale {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Set.Ioc 0 T, g s = ENNReal.ofReal T * ∫⁻ r in Set.Ioc 0 1, g (T * r) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have e : (fun r => (Set.Ioc (0 : ℝ) 1).indicator (fun r => g (T * r)) r) =
      fun r => (Set.Ioc 0 T).indicator g (T * r) := by
    funext r
    have hmem : r ∈ Set.Ioc (0 : ℝ) 1 ↔ T * r ∈ Set.Ioc 0 T := by
      simp only [Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨mul_pos hT h1, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨pos_of_mul_pos_right h1 hT.le, by nlinarith⟩
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmem.1 hr)]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun h => hr (hmem.2 h))]
  rw [e, ← lintegral_map (hg.indicator measurableSet_Ioc) (measurable_const_mul T),
    Real.map_volume_mul_left hT.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.2 hT),
    ← ENNReal.ofReal_mul hT.le, mul_inv_cancel₀ hT.ne', ENNReal.ofReal_one, one_mul]

/-- A lower integral on `[0, 1]` as one on `(0, 1] ⊆ ℝ`. -/
lemma lintegral_unit_eq (F : unitInterval → ℝ≥0∞) :
    ∫⁻ r, F r ∂(volume : Measure unitInterval) = ∫⁻ r in Set.Ioc (0 : ℝ) 1, F (projI r) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h := unitInterval.measurePreserving_coe.lintegral_comp_emb unitInterval.measurableEmbedding_coe
    (fun r => F (projI r))
  simpa only [projI_coe] using h

variable {Ω : Type} {α κ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [Fintype κ]
  {K : Set (α × (κ → ℝ))} {T : ℝ≥0} {X : Ω → α} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

/-- The energy `∫_0^T |b|²` along a rescaled path started at time `0`. -/
noncomputable def energyK (K : Set (α × (κ → ℝ))) (T : ℝ≥0) (x : α) (w : EuclideanSpace ℝ κ)
    (γ : WienerPath κ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (‖pathDrift K T 0 x w γ s‖ ^ 2)

lemma energyK_eq (hK : MeasurableSet K) (hT : 0 < T) {x : α} {w : EuclideanSpace ℝ κ}
    (h0 : heatK K T 0 x w ≠ 0) (γ : WienerPath κ) :
    energyK K T x w γ = ∫⁻ r, ENNReal.ofReal
      (‖driftProcess (endDensity K T 0 x w) (isEndpointDensity_endDensity hK h0) γ r‖ ^ 2) := by
  have hT' : (0 : ℝ) < T := hT
  have hm : Measurable fun s => ENNReal.ofReal (‖pathDrift K T 0 x w γ s‖ ^ 2) := by
    have h1 : Measurable fun s : ℝ => (((x, w), γ), s) := measurable_const.prodMk measurable_id
    exact ENNReal.measurable_ofReal.comp (((measurable_pathDrift (t := 0) hK).comp h1).norm.pow_const 2)
  rw [energyK, setLIntegral_Ioc_scale hT' hm, lintegral_unit_eq]
  have hne : ∀ᵐ ρ : ℝ, ρ ≠ 1 := by
    simp [ae_iff, measure_singleton]
  have hcongr : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖pathDrift K T 0 x w γ (T * r)‖ ^ 2) =
      ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (T : ℝ)⁻¹ * ENNReal.ofReal
        (‖driftProcess (endDensity K T 0 x w) (isEndpointDensity_endDensity hK h0) γ (projI r)‖ ^ 2) := by
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hne] with ρ hρ1 hρ
    have hρ' : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, lt_of_le_of_ne hρ.2 hρ1⟩
    have e : (T : ℝ) * ρ = ((0 : ℝ≥0) : ℝ) + ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) * ρ := by simp
    rw [e, pathDrift_eq hK hT h0 γ hρ', norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, NNReal.coe_zero, sub_zero, Real.sq_sqrt hT'.le,
      ENNReal.ofReal_mul (inv_nonneg.2 hT'.le)]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hT'.le,
    mul_inv_cancel₀ hT'.ne', ENNReal.ofReal_one, one_mul]

lemma lintegral_endW_mul_energyK (hK : MeasurableSet K) (hT : 0 < T) (x : α) (w : EuclideanSpace ℝ κ) :
    ∫⁻ γ, endW K T 0 x w γ * energyK K T x w γ ∂(wienerMeasure κ) =
      ENNReal.ofReal (2 * Real.negMulLog (heatK K T 0 x w).toReal) := by
  have hE : Measurable (endW K T 0 x w) := by
    have h1 : Measurable fun γ : WienerPath κ => ((x, w), γ) := measurable_const.prodMk measurable_id
    exact (measurable_endW hK).comp h1
  have hEn : Measurable (energyK K T x w) := by
    have h1 : Measurable fun p : WienerPath κ × ℝ => (((x, w), p.1), p.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact (ENNReal.measurable_ofReal.comp
      (((measurable_pathDrift (T := T) (t := 0) hK).comp h1).norm.pow_const 2)).lintegral_prod_right'
  by_cases h0 : heatK K T 0 x w = 0
  · have hz : endW K T 0 x w =ᵐ[wienerMeasure κ] 0 :=
      (lintegral_eq_zero_iff hE).1 (by rw [lintegral_endW hK, h0])
    rw [h0, ENNReal.toReal_zero, Real.negMulLog_zero, mul_zero, ENNReal.ofReal_zero]
    refine (lintegral_eq_zero_iff' (hE.mul hEn).aemeasurable).2 ?_
    filter_upwards [hz] with γ hγ
    simp [hγ]
  have hf := isEndpointDensity_endDensity hK h0
  have hfm : Measurable fun γ : WienerPath κ => endDensity K T 0 x w (γ 1) :=
    (measurable_endDensity hK 0 x w).comp measurable_eval_one
  have hlog : 0 ≤ -Real.log (heatK K T 0 x w).toReal :=
    neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact heatK_le_one _ _ _)))
  calc ∫⁻ γ, endW K T 0 x w γ * energyK K T x w γ ∂(wienerMeasure κ)
      = ∫⁻ γ, heatK K T 0 x w * (endDensity K T 0 x w (γ 1) * energyK K T x w γ) ∂(wienerMeasure κ) := by
        refine lintegral_congr fun γ => ?_
        rw [endW_eq_mul h0, mul_assoc]
    _ = heatK K T 0 x w * ∫⁻ γ, energyK K T x w γ ∂(endpointTilt κ (endDensity K T 0 x w)) := by
        rw [lintegral_const_mul _ (f := fun γ : WienerPath κ => endDensity K T 0 x w (γ 1) * energyK K T x w γ)
          (hfm.mul hEn), endpointTilt,
          lintegral_withDensity_eq_lintegral_mul _ (f := fun γ : WienerPath κ => endDensity K T 0 x w (γ 1)) hfm hEn]
        rfl
    _ = heatK K T 0 x w * (2 * ENNReal.ofReal (-Real.log (heatK K T 0 x w).toReal)) := by
        simp_rw [energyK_eq hK hT h0]
        rw [lintegral_lintegral_sq_driftProcess_eq_two_mul_klDiv hf, klDiv_endDensity hK h0]
    _ = _ := by
        rw [← ENNReal.ofReal_toReal (heatK_ne_top (K := K) (T := T) 0 x w), ENNReal.toReal_ofReal
          ENNReal.toReal_nonneg, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, Real.negMulLog]
        congr 1
        ring

/-- `P(A) = ∫ h(0, X, W_0) dP`. -/
lemma measure_setA (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (hT : 0 < T) :
    P (setA K T X W) = ∫⁻ ω, heatK K T 0 (X ω) (vecAt W 0 ω) ∂P := by
  have := hW.1
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  let F : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) → ℝ≥0∞ := fun q =>
    endW K T 0 q.1.1 q.1.2 q.2.1
  have hF : Measurable F := (measurable_endW hK).comp (measurable_fst.prodMk measurable_snd.fst)
  have h := setLIntegral_freeze (P := P) (ℱ := ℱ) (s := 0) (V := fun ω => (X ω, vecAt W 0 ω))
    (Y := fun ω => (scaledPath W hc 0 T ω, incrAfter W T ω)) (hX.prodMk (measurable_vecAt hW 0))
    ((measurable_scaledPath hW (zero_le : (0 : ℝ≥0) ≤ T)).prodMk (measurable_incrAfter hW T))
    (indep_pathPair hW (zero_le : (0 : ℝ≥0) ≤ T)) MeasurableSet.univ hF
  simp only [Measure.restrict_univ] at h
  rw [← setLIntegral_one, ← lintegral_indicator hAm]
  calc ∫⁻ ω, (setA K T X W).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
      = ∫⁻ ω, F ((X ω, vecAt W 0 ω), (scaledPath W hc 0 T ω, incrAfter W T ω)) ∂P :=
        lintegral_congr fun ω => setA_eq_endW (hc := hc) hT ω
    _ = _ := by
        rw [h, map_pathPair hW hT]
        refine lintegral_congr fun ω => ?_
        rw [lintegral_prod (fun y => F ((X ω, vecAt W 0 ω), y)) (hF.comp measurable_prodMk_left).aemeasurable]
        simp only [F, lintegral_const, measure_univ, mul_one]
        exact lintegral_endW hK _ _

/-- `∫_A ∫_0^T |β|² dP = ∫ 2 negMulLog(h(0, X, W_0)) dP`. -/
lemma setLIntegral_energy (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (hT : 0 < T) :
    ∫⁻ ω in setA K T X W, (∫⁻ s in Set.Ioc (0 : ℝ) T,
      ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (2 * Real.negMulLog (heatK K T 0 (X ω) (vecAt W 0 ω)).toReal) ∂P := by
  have := hW.1
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  let F : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) → ℝ≥0∞ := fun q =>
    endW K T 0 q.1.1 q.1.2 q.2.1 * energyK K T q.1.1 q.1.2 q.2.1
  have hEn : Measurable fun q : (α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ)) =>
      energyK K T q.1.1 q.1.2 q.2.1 := by
    have h1 : Measurable fun p : ((α × EuclideanSpace ℝ κ) × (WienerPath κ × (κ → ℝ≥0 → ℝ))) × ℝ =>
        ((p.1.1, p.1.2.1), p.2) := (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd
    exact (ENNReal.measurable_ofReal.comp
      (((measurable_pathDrift (T := T) (t := 0) hK).comp h1).norm.pow_const 2)).lintegral_prod_right'
  have hF : Measurable F := ((measurable_endW hK).comp (measurable_fst.prodMk measurable_snd.fst)).mul hEn
  have h := setLIntegral_freeze (P := P) (ℱ := ℱ) (s := 0) (V := fun ω => (X ω, vecAt W 0 ω))
    (Y := fun ω => (scaledPath W hc 0 T ω, incrAfter W T ω)) (hX.prodMk (measurable_vecAt hW 0))
    ((measurable_scaledPath hW (zero_le : (0 : ℝ≥0) ≤ T)).prodMk (measurable_incrAfter hW T))
    (indep_pathPair hW (zero_le : (0 : ℝ≥0) ≤ T)) MeasurableSet.univ hF
  simp only [Measure.restrict_univ] at h
  rw [← lintegral_indicator hAm]
  calc _ = ∫⁻ ω, F ((X ω, vecAt W 0 ω), (scaledPath W hc 0 T ω, incrAfter W T ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        have h1 := setA_eq_endW (K := K) (X := X) (hc := hc) hT ω
        have h2 : ∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2) =
            energyK K T (X ω) (vecAt W 0 ω) (scaledPath W hc 0 T ω) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, EuclideanSpace.norm_sq_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [betaK_eq_pathDrift (hc := hc) hT ω i hs.1.le, Real.norm_eq_abs, sq_abs]
        by_cases hA : ω ∈ setA K T X W
        · rw [Set.indicator_of_mem hA] at h1 ⊢
          simp only [F, ← h1, one_mul, h2]
        · rw [Set.indicator_of_notMem hA] at h1 ⊢
          simp only [F, ← h1, zero_mul]
    _ = _ := by
        rw [h, map_pathPair hW hT]
        refine lintegral_congr fun ω => ?_
        rw [lintegral_prod (fun y => F ((X ω, vecAt W 0 ω), y)) (hF.comp measurable_prodMk_left).aemeasurable]
        simp only [F, lintegral_const, measure_univ, mul_one]
        exact lintegral_endW_mul_energyK hK hT _ _

/-- **Jensen for `negMulLog`.** -/
lemma lintegral_negMulLog_le [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable φ)
    (h0 : ∀ ω, 0 ≤ φ ω) (h1 : ∀ ω, φ ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (2 * Real.negMulLog (φ ω)) ∂P ≤ ENNReal.ofReal (2 * Real.negMulLog (∫ ω, φ ω ∂P)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_negMulLog.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hmem : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => ⟨h0 ω, h1 ω⟩
  have hφi : Integrable φ P := by
    refine Integrable.of_bound (C := 1) hφ.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact h1 ω
  have hgi : Integrable (fun ω => Real.negMulLog (φ ω)) P :=
    Integrable.of_bound (C := C) (Real.continuous_negMulLog.measurable.comp hφ).aestronglyMeasurable
      (ae_of_all _ fun ω => hC _ (hmem ω))
  have hnn : ∀ ω, 0 ≤ Real.negMulLog (φ ω) := fun ω => Real.negMulLog_nonneg (h0 ω) (h1 ω)
  rw [← ofReal_integral_eq_lintegral_ofReal (hgi.const_mul 2)
    (ae_of_all _ fun ω => mul_nonneg zero_le_two (hnn ω)), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Real.concaveOn_negMulLog.le_map_integral Real.continuous_negMulLog.continuousOn isClosed_Ici
    (ae_of_all _ fun ω => h0 ω) hφi hgi

/-- **The energy bound** `∫ ∫_0^T |β|² dP[|A] ≤ 2 log (1 / P(A))`. -/
lemma energy_le (hK : MeasurableSet K) (hW : IsBrownianFamily P ℱ W)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hX : Measurable[ℱ 0] X) (hT : 0 < T) :
    ∫⁻ ω in setA K T X W, (∫⁻ s in Set.Ioc (0 : ℝ) T,
        ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2)) ∂P ≤
      ENNReal.ofReal (2 * Real.negMulLog (P (setA K T X W)).toReal) := by
  have := hW.1
  have hh : Measurable fun ω => heatK K T 0 (X ω) (vecAt W 0 ω) :=
    (measurable_heatK (T := T) hK).comp ((measurable_const (a := (0 : ℝ≥0))).prodMk
      ((hX.prodMk (measurable_vecAt hW 0)).mono (ℱ.le 0) le_rfl))
  rw [setLIntegral_energy hK hW hc hX hT, measure_setA hK hW hc hX hT,
    ← integral_toReal hh.aemeasurable (ae_of_all _ fun ω => (heatK_ne_top _ _ _).lt_top)]
  exact lintegral_negMulLog_le (ENNReal.measurable_toReal.comp hh) (fun _ => ENNReal.toReal_nonneg)
    (fun ω => ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact heatK_le_one _ _ _))

end QD.FollmerDrift
