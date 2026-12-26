module

public import QD.Proofs.ItoIntegralExists.Dyadic
public import QD.Proofs.ItoIntegralExists.Mart
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Optional stopping in continuous time

For a martingale `M` with almost surely continuous paths that is progressive, `M_σ = E[M_t | ℱ_σ]` for every stopping time
`σ ≤ t` (dyadic ceilings of `σ`, the countable-range optional sampling theorem of Mathlib, uniform integrability of conditional
expectations and Vitali's theorem). Consequences: stopped martingales are martingales, and the property "progressive martingale
with almost surely continuous paths" is stable under stopping.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A process a.e. equal at each time to a martingale, and adapted, is a martingale. -/
theorem martingale_congr_ae {M N : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P) (hN : StronglyAdapted ℱ N)
    (h : ∀ t, N t =ᵐ[P] M t) : Martingale N ℱ P :=
  ⟨hN, fun s t hst ↦ (condExp_congr_ae (h t)).trans ((hM.2 s t hst).trans (h s).symm)⟩

/-- Continuity of stopped paths. -/
theorem continuous_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : Continuous fun t ↦ X t ω) : Continuous fun t ↦ stoppedProcess X τ t ω := by
  simp only [stoppedProcess]
  cases hτ : τ ω
  · have : (fun t : ℝ≥0 ↦ X (min (t : WithTop ℝ≥0) ⊤).untopA ω) = fun t ↦ X t ω := by
      funext t
      rw [min_eq_left le_top, untopA_coe]
    rw [this]
    exact h
  · rename_i s
    have : (fun t : ℝ≥0 ↦ X (min (t : WithTop ℝ≥0) (s : WithTop ℝ≥0)).untopA ω) = fun t ↦ X (min t s) ω := by
      funext t
      rw [← WithTop.coe_min, untopA_coe]
    rw [this]
    exact h.comp (continuous_id.min continuous_const)

theorem measurableSet_bot_lt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ 0] {ω | ⊥ < τ ω} := by
  have : {ω | ⊥ < τ ω} = {ω | τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rfl
  rw [this]
  exact (hτ.measurableSet_le 0).compl

/-- **Optional stopping**: `M_σ = E[M_t | ℱ_σ]` for a stopping time `σ ≤ t`. -/
theorem stoppedValue_ae_eq_condExp_cont [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hprog : IsStronglyProgressive ℱ M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hle : ∀ ω, σ ω ≤ t) :
    stoppedValue M σ =ᵐ[P] condExp (hσ.measurableSpace) P (M t) := by
  set σm : ℕ → Ω → WithTop ℝ≥0 := fun m ω ↦ min (ceilST m σ ω) (t : WithTop ℝ≥0) with hσm_def
  have hσm : ∀ m, IsStoppingTime ℱ (σm m) := fun m ↦ (isStoppingTime_ceilST hσ m).min_const t
  have hσm_le : ∀ m ω, σm m ω ≤ t := fun m ω ↦ min_le_right _ _
  have hcount : ∀ m, (Set.range (σm m)).Countable := fun m ↦
    ((countable_range_ceilST m σ).image fun x ↦ min x (t : WithTop ℝ≥0)).mono
      (by rintro _ ⟨ω, rfl⟩; exact ⟨_, ⟨ω, rfl⟩, rfl⟩)
  have hrep : ∀ m, stoppedValue M (σm m) =ᵐ[P] condExp ((hσm m).measurableSpace) P (M t) := fun m ↦
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hσm m) (hσm_le m) (hcount m)
  have hle_ms : ∀ m, hσ.measurableSpace ≤ (hσm m).measurableSpace := fun m ↦
    hσ.measurableSpace_mono (hσm m) fun ω ↦ le_min (le_ceilST m σ ω) (hle ω)
  have hset : ∀ m A, MeasurableSet[hσ.measurableSpace] A →
      ∫ ω in A, stoppedValue M (σm m) ω ∂P = ∫ ω in A, M t ω ∂P := by
    intro m A hA
    rw [integral_congr_ae (ae_restrict_of_ae (hrep m))]
    exact setIntegral_condExp ((hσm m).measurableSpace_le_of_le (hσm_le m)) (hM.integrable t) (hle_ms m A hA)
  have hUI : UniformIntegrable (fun m ↦ stoppedValue M (σm m)) 1 P :=
    ((hM.integrable t).uniformIntegrable_condExp fun m ↦ (hσm m).measurableSpace_le_of_le (hσm_le m)).ae_eq
      fun m ↦ (hrep m).symm
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ stoppedValue M (σm m) ω) atTop (𝓝 (stoppedValue M σ ω)) := by
    filter_upwards [hc] with ω hω
    have h := tendsto_min_ceilST σ ω t
    rw [min_eq_right (hle ω)] at h
    have heq : (fun m ↦ (σm m ω).untopA) = fun m ↦ (min (t : WithTop ℝ≥0) (ceilST m σ ω)).untopA := by
      funext m
      simp only [hσm_def, min_comm]
    simp only [stoppedValue]
    refine (hω.tendsto _).comp ?_
    rw [heq]
    exact h.mono_right nhdsWithin_le_nhds
  have hint : Integrable (stoppedValue M σ) P := hUI.integrable_of_ae_tendsto hlim
  have hL1 : Tendsto (fun m ↦ eLpNorm (stoppedValue M (σm m) - stoppedValue M σ) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun m ↦ hUI.aestronglyMeasurable m)
      (memLp_one_iff_integrable.mpr hint) hUI.unifIntegrable hlim
  refine (ae_eq_condExp_of_forall_setIntegral_eq (hσ.measurableSpace_le_of_le hle) (hM.integrable t)
    (fun s _ _ ↦ hint.integrableOn) (fun A hA _ ↦ ?_) ?_)
  · have h1 : Tendsto (fun m ↦ ∫ ω in A, stoppedValue M (σm m) ω ∂P) atTop
        (𝓝 (∫ ω in A, stoppedValue M σ ω ∂P)) := by
      refine tendsto_setIntegral_of_L1 _ hint.aestronglyMeasurable
        (Eventually.of_forall fun m ↦ memLp_one_iff_integrable.mp (hUI.memLp m)) ?_ A
      refine hL1.congr fun m ↦ ?_
      rw [eLpNorm_one_eq_lintegral_enorm ((hUI.aestronglyMeasurable m).sub hint.aestronglyMeasurable)]
      rfl
    simp only [hset _ A hA] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact (measurable_stoppedValue hprog hσ).aestronglyMeasurable

theorem integrable_stoppedValue_cont [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hprog : IsStronglyProgressive ℱ M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hle : ∀ ω, σ ω ≤ t) : Integrable (stoppedValue M σ) P :=
  integrable_condExp.congr (stoppedValue_ae_eq_condExp_cont hM hprog hc hσ hle).symm

/-- Stopped values of an `L²` martingale are in `L²`. -/
theorem memLp_stoppedValue_cont [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hprog : IsStronglyProgressive ℱ M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hle : ∀ ω, σ ω ≤ t) (h2 : MemLp (M t) 2 P) :
    MemLp (stoppedValue M σ) 2 P := by
  have h := stoppedValue_ae_eq_condExp_cont hM hprog hc hσ hle
  exact (memLp_congr_ae h).mpr ((eLpNorm_condExp_le_eLpNorm _ (by norm_num)).trans_lt h2.eLpNorm_lt_top)

/-- `E[Z M_t] = E[Z M_σ]` for `Z ∈ L²` measurable for `ℱ_σ` and `M_t ∈ L²`. -/
theorem integral_mul_stoppedValue [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hprog : IsStronglyProgressive ℱ M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hle : ∀ ω, σ ω ≤ t) (h2 : MemLp (M t) 2 P) {Z : Ω → ℝ}
    (hZm : @StronglyMeasurable Ω ℝ _ (hσ.measurableSpace) Z) (hZ2 : MemLp Z 2 P) :
    ∫ ω, Z ω * M t ω ∂P = ∫ ω, Z ω * stoppedValue M σ ω ∂P := by
  have hm := hσ.measurableSpace_le_of_le hle
  have hZt : Integrable (Z * M t) P := hZ2.integrable_mul h2
  have h1 := condExp_mul_of_stronglyMeasurable_left hZm hZt (hM.integrable t)
  have h2' := stoppedValue_ae_eq_condExp_cont hM hprog hc hσ hle
  calc ∫ ω, Z ω * M t ω ∂P = ∫ ω, (condExp (hσ.measurableSpace) P (Z * M t)) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, Z ω * stoppedValue M σ ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2'] with ω h1ω h2ω
      simp only [Pi.mul_apply] at h1ω
      rw [h1ω, h2ω]

theorem measurableSet_inter_lt {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {s : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    MeasurableSet[((isStoppingTime_const ℱ s).min hτ).measurableSpace] (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) := by
  have hT : MeasurableSet[ℱ s] {ω | (s : WithTop ℝ≥0) < τ ω} := by
    have := (hτ.measurableSet_le s).compl
    simpa only [Set.compl_ofPred, not_le] using this
  have hAT := hA.inter hT
  refine (IsStoppingTime.measurableSet _ _).mpr ⟨le_iSup (fun i ↦ ℱ i) s _ hAT, fun i ↦ ?_⟩
  by_cases hsi : s ≤ i
  · have : A ∩ {ω | (s : WithTop ℝ≥0) < τ ω} ∩ {ω | min (s : WithTop ℝ≥0) (τ ω) ≤ i} =
        A ∩ {ω | (s : WithTop ℝ≥0) < τ ω} :=
      Set.inter_eq_left.mpr fun ω _ ↦ (min_le_left _ _).trans (WithTop.coe_le_coe.mpr hsi)
    rw [this]
    exact ℱ.mono hsi _ hAT
  · have : A ∩ {ω | (s : WithTop ℝ≥0) < τ ω} ∩ {ω | min (s : WithTop ℝ≥0) (τ ω) ≤ i} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      rw [min_eq_left h1.2.le] at h2
      exact hsi (WithTop.coe_le_coe.mp h2)
    rw [this]
    exact @MeasurableSet.empty _ (ℱ i)

/-- **Stopped martingales** (continuous paths, progressive) are martingales. -/
theorem martingale_stoppedProcess_cont [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hprog : IsStronglyProgressive ℱ M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : Martingale (stoppedProcess M τ) ℱ P := by
  have hst : ∀ t : ℝ≥0, IsStoppingTime ℱ fun ω ↦ min (t : WithTop ℝ≥0) (τ ω) := fun t ↦
    (isStoppingTime_const ℱ t).min hτ
  have hst_le : ∀ (t : ℝ≥0) ω, min (t : WithTop ℝ≥0) (τ ω) ≤ t := fun t ω ↦ min_le_left _ _
  have hint : ∀ t, Integrable (stoppedProcess M τ t) P := fun t ↦
    integrable_stoppedValue_cont hM hprog hc (hst t) (hst_le t)
  refine martingale_of_setIntegral_eq (hprog.stronglyAdapted_stoppedProcess hτ) hint fun s t hst' A hA ↦ ?_
  have hT : MeasurableSet {ω | (s : WithTop ℝ≥0) < τ ω} := by
    have := ℱ.le s _ ((hτ.measurableSet_le s).compl)
    simpa only [Set.compl_ofPred, not_le] using this
  rw [← integral_inter_add_sdiff hT (hint t).integrableOn, ← integral_inter_add_sdiff hT (hint s).integrableOn]
  congr 1
  · have hB := measurableSet_inter_lt hτ hA
    have hmono : ((hst s)).measurableSpace ≤ (hst t).measurableSpace :=
      (hst s).measurableSpace_mono (hst t) fun ω ↦ min_le_min_right _ (WithTop.coe_le_coe.mpr hst')
    have e1 : ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}, stoppedProcess M τ t ω ∂P =
        ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}, M t ω ∂P := by
      rw [stoppedProcess_eq_stoppedValue,
        integral_congr_ae (ae_restrict_of_ae (stoppedValue_ae_eq_condExp_cont hM hprog hc (hst t) (hst_le t)))]
      exact setIntegral_condExp ((hst t).measurableSpace_le_of_le (hst_le t)) (hM.integrable t) (hmono _ hB)
    have e2 : ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}, stoppedProcess M τ s ω ∂P =
        ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}, M s ω ∂P := by
      rw [stoppedProcess_eq_stoppedValue,
        integral_congr_ae (ae_restrict_of_ae (stoppedValue_ae_eq_condExp_cont hM hprog hc (hst s) (hst_le s)))]
      exact setIntegral_condExp ((hst s).measurableSpace_le_of_le (hst_le s)) (hM.integrable s) hB
    have hAT : MeasurableSet[ℱ s] (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) := by
      refine hA.inter ?_
      have := (hτ.measurableSet_le s).compl
      simpa only [Set.compl_ofPred, not_le] using this
    rw [e1, e2]
    exact (hM.setIntegral_eq hst' hAT).symm
  · refine setIntegral_congr_fun ((ℱ.le s _ hA).diff hT) fun ω hω ↦ ?_
    have h : τ ω ≤ s := not_lt.mp hω.2
    simp only [stoppedProcess, min_eq_right h, min_eq_right (h.trans (WithTop.coe_le_coe.mpr hst'))]

/-- Progressive martingales with almost surely continuous paths. -/
def IsGoodMart (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  Martingale X ℱ P ∧ IsStronglyProgressive ℱ X ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω

theorem IsGoodMart.indicator {X : ℝ≥0 → Ω → ℝ} (hX : IsGoodMart ℱ P X) {S : Set Ω} (hS : MeasurableSet[ℱ 0] S) :
    IsGoodMart ℱ P fun t ↦ S.indicator (X t) := by
  refine ⟨⟨fun t ↦ (hX.1.1 t).indicator (ℱ.mono bot_le _ hS), fun s t hst ↦ ?_⟩, fun t ↦ ?_, ?_⟩
  · refine (condExp_indicator (hX.1.integrable t) (ℱ.mono bot_le _ hS)).trans ?_
    filter_upwards [hX.1.2 s t hst] with ω h
    simp only [Set.indicator]
    split_ifs <;> simp [h]
  · exact (hX.2.1 t).indicator (measurable_snd (ℱ.mono bot_le _ hS))
  · filter_upwards [hX.2.2] with ω h
    by_cases hω : ω ∈ S
    · simpa [Set.indicator, hω] using h
    · simpa [Set.indicator, hω] using continuous_const

theorem isStable_goodMart [IsFiniteMeasure P] : IsStable ℱ (IsGoodMart ℱ P) := by
  intro X hX τ hτ
  have hX' := hX.indicator (measurableSet_bot_lt hτ)
  refine ⟨martingale_stoppedProcess_cont hX'.1 hX'.2.1 hX'.2.2 hτ, hX'.2.1.stoppedProcess hτ, ?_⟩
  filter_upwards [hX'.2.2] with ω h using continuous_stoppedProcess h

end QD.ItoIntegralExists
