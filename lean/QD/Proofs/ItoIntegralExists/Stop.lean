module

public import QD.Proofs.ItoIntegralExists.H2b
public import QD.Proofs.ItoIntegralExists.OST

/-!
# Stopping `H²` integrals

`stopF τ f` is the integrand `f` set to zero after the stopping time `τ`. Main result `IsH2Int.stop`: the integral of `stopF τ f`
is indistinguishable from the integral of `f` stopped at `τ`. Proof: `E[(I_{t∧τ} - J_t)²] = 0`, computed with the brackets of
`H2b` and optional stopping (`OST`). Also: simple integrals are `H²` integrals, `H²` integrals depend on the integrand only up to
product-null sets, and vanish at time `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The integrand `f` set to zero after the time `τ`. -/
noncomputable def stopF (τ : Ω → WithTop ℝ≥0) (f : κ → ℝ≥0 → Ω → ℝ) (i : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  {ω' | (s : WithTop ℝ≥0) ≤ τ ω'}.indicator (f i s) ω

theorem coe_untopA_min_le (t : ℝ≥0) (x : WithTop ℝ≥0) : (((min (t : WithTop ℝ≥0) x).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ x := by
  cases x
  · rw [min_eq_left le_top, untopA_coe]; exact le_top
  · rename_i r
    rw [← WithTop.coe_min, untopA_coe]; exact WithTop.coe_le_coe.mpr (min_le_right _ _)

theorem isStronglyProgressive_stop {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : IsStronglyProgressive ℱ fun s ↦ {ω | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (u s) := by
  intro t
  have hS : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
      {p : Set.Iic t × Ω | τ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} := by
    have heq : {p : Set.Iic t × Ω | τ p.2 < ((p.1 : ℝ≥0) : WithTop ℝ≥0)} = ⋃ q : ℚ,
        ({p : Set.Iic t × Ω | ((q : ℝ).toNNReal) < (p.1 : ℝ≥0)} ∩
          {p | τ p.2 ≤ ((min ((q : ℝ).toNNReal) t : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        cases hτp : τ p.2
        · rw [hτp] at h; exact absurd h not_top_lt
        · rename_i r
          rw [hτp] at h
          have hr : r < (p.1 : ℝ≥0) := WithTop.coe_lt_coe.mp h
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (r : ℝ) < ((p.1 : ℝ≥0) : ℝ) from hr)
          have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg r).trans hq1.le
          have e : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
          refine ⟨q, ?_, ?_⟩
          · rw [← NNReal.coe_lt_coe, e]; exact hq2
          · refine WithTop.coe_le_coe.mpr (le_min ?_ (hr.le.trans p.1.2))
            rw [← NNReal.coe_le_coe, e]; exact hq1.le
      · rintro ⟨q, h1, h2⟩
        exact lt_of_le_of_lt h2 (WithTop.coe_lt_coe.mpr ((min_le_left _ _).trans_lt h1))
    rw [heq]
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)
    · exact measurable_snd (ℱ.mono (min_le_right _ _) _ (hτ.measurableSet_le _))
  have := (hu t).indicator hS.compl
  convert this using 1
  funext p
  simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  split_ifs <;> rfl

theorem sq_indicator_le {S : Set Ω} {u : Ω → ℝ} (ω : Ω) : S.indicator u ω ^ 2 ≤ u ω ^ 2 := by
  by_cases h : ω ∈ S
  · simp [h]
  · simp [h, sq_nonneg]

theorem IsH2.stop [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hf : IsH2 ℱ P f T) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) : IsH2 ℱ P (stopF τ f) T := by
  refine ⟨fun i ↦ isStronglyProgressive_stop (hf.prog i) hτ, fun i s ω hs ↦ ?_, ?_⟩
  · simp [stopF, hf.vanish i s ω hs]
  · refine ne_top_of_le_ne_top hf.fin (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_)
    exact Finset.sum_le_sum fun i _ ↦ sq_indicator_le p.2

/-- Cutting an interval integral at a time `x`. -/
theorem integral_cut {g h : ℝ → ℝ} {t : ℝ≥0} (x : WithTop ℝ≥0) (hh : IntervalIntegrable h volume 0 t)
    (hg : ∀ s : ℝ, 0 < s → s ≤ t → g s = if (s.toNNReal : WithTop ℝ≥0) ≤ x then h s else 0) :
    ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..((min (t : WithTop ℝ≥0) x).untopA : ℝ), h s := by
  by_cases htx : (t : WithTop ℝ≥0) ≤ x
  · rw [min_eq_left htx, untopA_coe]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
    have hc : (s.toNNReal : WithTop ℝ≥0) ≤ x :=
      (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans htx
    rw [hg s hs.1 hs.2]
    simp only [hc, ↓reduceIte]
  · push Not at htx
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp htx.ne_top
    have hrt : r < t := WithTop.coe_lt_coe.mp htx
    rw [← WithTop.coe_min, untopA_coe, min_eq_right hrt.le]
    have hrt' : (r : ℝ) ≤ t := by exact_mod_cast hrt.le
    have hgr : Set.EqOn h g (Set.uIoc 0 (r : ℝ)) := by
      intro s hs
      rw [Set.uIoc_of_le (NNReal.coe_nonneg r)] at hs
      have hc : (s.toNNReal : WithTop ℝ≥0) ≤ r := WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      rw [hg s hs.1 (hs.2.trans hrt')]
      simp only [hc, ↓reduceIte]
    have hg0 : Set.EqOn (fun _ ↦ (0 : ℝ)) g (Set.uIoc (r : ℝ) t) := by
      intro s hs
      rw [Set.uIoc_of_le hrt'] at hs
      have hc : ¬ (s.toNNReal : WithTop ℝ≥0) ≤ r := by
        intro hc
        have := Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp hc)
        linarith [hs.1]
      rw [hg s ((NNReal.coe_nonneg r).trans_lt hs.1) hs.2]
      simp only [hc, ↓reduceIte]
    have h1 : IntervalIntegrable g volume 0 r :=
      (hh.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg r, hrt'⟩)))).congr hgr
    have h2 : IntervalIntegrable g volume r t := (intervalIntegrable_const (c := (0 : ℝ))).congr hg0
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have e2 : ∫ s in (r : ℝ)..t, g s = 0 := by
      rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ hg0 hs)]
      simp
    rw [e2, add_zero]
    exact (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ hgr hs)).symm

theorem continuous_timeInt {h : ℝ → ℝ} (hh : ∀ T : ℝ≥0, IntervalIntegrable h volume 0 T) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..t, h s := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hon : ContinuousOn (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, h s) (Set.uIcc 0 ((t₀ + 1 : ℝ≥0) : ℝ)) :=
    intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (by simp)).mp (hh (t₀ + 1)))
  have hon' : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..t, h s) (Set.Iic (t₀ + 1)) := by
    refine hon.comp NNReal.continuous_coe.continuousOn fun t ht ↦ ?_
    exact Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩)
  exact hon'.continuousAt (Iic_mem_nhds (lt_add_one t₀))

theorem ae_intervalIntegrable_mul [Fintype κ] [SFinite P] {f g : κ → ℝ≥0 → Ω → ℝ} {T T' : ℝ≥0}
    (hf : IsH2 ℱ P f T) (hg : IsH2 ℱ P g T') :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s ↦ ∑ i, f i s.toNNReal ω * g i s.toNNReal ω) volume 0 t := by
  filter_upwards [ae_memLp_of_eLpNorm (measurable_vecOf_of_progressive hf.prog) hf.eLpNorm_ne_top,
    ae_memLp_of_eLpNorm (measurable_vecOf_of_progressive hg.prog) hg.eLpNorm_ne_top] with ω h1 h2 t
  have hint : IntegrableOn (fun s : ℝ ↦ ∑ i, f i s.toNNReal ω * g i s.toNNReal ω) (Set.Ici 0) :=
    integrable_finsetSum _ fun i _ ↦ (h1 i).integrable_mul (h2 i)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)).mpr
    (hint.mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))

/-- The bracket of two `H²` integrals, in a progressive version. -/
theorem exists_bracket_good [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f g : κ → ℝ≥0 → Ω → ℝ}
    {I J : ℝ≥0 → Ω → ℝ} {T T' : ℝ≥0} (hI : IsH2Int P ℱ W f I) (hJ : IsH2Int P ℱ W g J) (hf : IsH2 ℱ P f T)
    (hg : IsH2 ℱ P g T') : ∃ K, IsGoodMart ℱ P K ∧ ∀ᵐ ω ∂P, ∀ t, K t ω =
      I t ω * J t ω - ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω := by
  have := bm_prob hW
  have hu : IsStronglyProgressive ℱ fun s ω ↦ ∑ i, f i s ω * g i s ω := fun t ↦
    (Finset.measurable_sum _ fun i _ ↦ ((hf.prog i t).measurable.mul (hg.prog i t).measurable)).stronglyMeasurable
  have hadp : StronglyAdapted ℱ (fun t ω ↦ I t ω * J t ω -
      ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω) := fun t ↦
    ((hI.prog.stronglyAdapted t).mul (hJ.prog.stronglyAdapted t)).sub
      (measurable_integral_progressive hu (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω * J t ω -
      ∫ s in (0 : ℝ)..t, ∑ i, f i s.toNNReal ω * g i s.toNNReal ω := by
    filter_upwards [hI.cont, hJ.cont, ae_intervalIntegrable_mul hf hg] with ω h1 h2 h3
    exact (h1.mul h2).sub (continuous_timeInt h3)
  obtain ⟨K, hK, hKeq⟩ := exists_progressive_version hadp hc
  have hmart := martingale_congr_ae (IsH2Int.bracket hW hI hJ hf hg) hK.stronglyAdapted
    fun t ↦ by filter_upwards [hKeq] with ω h using (h t).symm
  refine ⟨K, ⟨hmart, hK, ?_⟩, ?_⟩
  · filter_upwards [hKeq, hc] with ω h1 h2
    simpa [← funext h1] using h2
  · filter_upwards [hKeq] with ω h t using (h t).symm

theorem tpm_Icc_zero (P : Measure Ω) : tpm P (Set.Icc 0 ((0 : ℝ≥0) : ℝ)) = 0 := by
  simp [tpm]

/-- `H²` integrals vanish at time `0`. -/
theorem IsH2Int.zero [Fintype κ] {f : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ} (hI : IsH2Int P ℱ W f I) :
    ∀ᵐ ω ∂P, I 0 ω = 0 := by
  have h := hI.approx _ _ (isSimpleInt_zero (ℱ := ℱ) (W := W)) 0
  rw [tpm_Icc_zero, eLpNorm_measure_zero, nonpos_iff_eq_zero] at h
  rw [eLpNorm_eq_zero_iff (by norm_num)] at h
  filter_upwards [h] with ω hω
  simpa using hω

theorem integral_stoppedValue_eq [IsFiniteMeasure P] {K : ℝ≥0 → Ω → ℝ} (hK : IsGoodMart ℱ P K)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {t : ℝ≥0} (hle : ∀ ω, σ ω ≤ t) :
    ∫ ω, stoppedValue K σ ω ∂P = ∫ ω, K 0 ω ∂P := by
  rw [integral_congr_ae (stoppedValue_ae_eq_condExp_cont hK.1 hK.2.1 hK.2.2 hσ hle),
    integral_condExp (hσ.measurableSpace_le_of_le hle), ← setIntegral_univ,
    ← hK.1.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ, setIntegral_univ]

theorem integral_good_eq [IsFiniteMeasure P] {K : ℝ≥0 → Ω → ℝ} (hK : IsGoodMart ℱ P K) (t : ℝ≥0) :
    ∫ ω, K t ω ∂P = ∫ ω, K 0 ω ∂P := by
  rw [← setIntegral_univ, ← hK.1.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ, setIntegral_univ]

/-- **Stopping `H²` integrals**: `I^τ` is the integral of `stopF τ f`. -/
theorem IsH2Int.stop [Fintype κ] (hW : IsBrownianFamily P ℱ W) {f : κ → ℝ≥0 → Ω → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} (hI : IsH2Int P ℱ W f I) (hf : IsH2 ℱ P f T) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hJ : IsH2Int P ℱ W (stopF τ f) J) : ∀ᵐ ω ∂P, ∀ t, stoppedProcess I τ t ω = J t ω := by
  have := bm_prob hW
  have hf' := hf.stop hτ
  have hIg : IsGoodMart ℱ P I := ⟨hI.martingale hW hf, hI.prog, hI.cont⟩
  have hJg : IsGoodMart ℱ P J := ⟨hJ.martingale hW hf', hJ.prog, hJ.cont⟩
  obtain ⟨K1, hK1, hK1e⟩ := exists_bracket_good hW hI hI hf hf
  obtain ⟨K2, hK2, hK2e⟩ := exists_bracket_good hW hJ hJ hf' hf'
  obtain ⟨K3, hK3, hK3e⟩ := exists_bracket_good hW hI hJ hf hf'
  have hI0 := hI.zero
  have hJ0 := hJ.zero
  have hz : ∀ {K X Y : ℝ≥0 → Ω → ℝ} {u v : κ → ℝ≥0 → Ω → ℝ}, (∀ᵐ ω ∂P, X 0 ω = 0) →
      (∀ᵐ ω ∂P, ∀ t, K t ω = X t ω * Y t ω - ∫ s in (0 : ℝ)..t, ∑ i, u i s.toNNReal ω * v i s.toNNReal ω) →
      ∫ ω, K 0 ω ∂P = 0 := by
    intro K X Y u v hX hK
    rw [integral_congr_ae (g := 0)]
    · simp
    · filter_upwards [hX, hK] with ω h1 h2
      simp [h2 0, h1]
  refine indist_of_ae_eq (fun t ↦ ?_) (by filter_upwards [hI.cont] with ω h using continuous_stoppedProcess h) hJ.cont
  set σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (t : WithTop ℝ≥0) (τ ω) with hσ_def
  have hσ : IsStoppingTime ℱ σ := (isStoppingTime_const ℱ t).min hτ
  have hle : ∀ ω, σ ω ≤ t := fun ω ↦ min_le_left _ _
  set a := stoppedValue I σ
  set c := stoppedValue J σ
  have ha2 : MemLp a 2 P := memLp_stoppedValue_cont hIg.1 hIg.2.1 hIg.2.2 hσ hle (hI.memLp hf t)
  have hc2 : MemLp c 2 P := memLp_stoppedValue_cont hJg.1 hJg.2.1 hJg.2.2 hσ hle (hJ.memLp hf' t)
  have hb2 : MemLp (J t) 2 P := hJ.memLp hf' t
  set α : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..((σ ω).untopA : ℝ), ∑ i, f i s.toNNReal ω * f i s.toNNReal ω
  have e1 : ∀ᵐ ω ∂P, stoppedValue K1 σ ω = a ω * a ω - α ω := by
    filter_upwards [hK1e] with ω h
    exact h _
  have e3 : ∀ᵐ ω ∂P, stoppedValue K3 σ ω = a ω * c ω - α ω := by
    filter_upwards [hK3e] with ω h
    rw [show stoppedValue K3 σ ω = K3 (σ ω).untopA ω from rfl, h (σ ω).untopA]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hs
    have hc : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω :=
      (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (coe_untopA_min_le t (τ ω))
    unfold stopF
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    rfl
  have e2 : ∀ᵐ ω ∂P, K2 t ω = J t ω * J t ω - α ω := by
    filter_upwards [hK2e, ae_intervalIntegrable_mul hf hf] with ω h hint
    rw [h t]
    congr 1
    refine integral_cut (τ ω) (hint t) fun s _ _ ↦ ?_
    unfold stopF
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  have hU1 : Integrable (stoppedValue K1 σ) P := integrable_stoppedValue_cont hK1.1 hK1.2.1 hK1.2.2 hσ hle
  have hU3 : Integrable (stoppedValue K3 σ) P := integrable_stoppedValue_cont hK3.1 hK3.2.1 hK3.2.2 hσ hle
  have hU2 : Integrable (K2 t) P := hK2.1.integrable t
  have i1 : ∫ ω, stoppedValue K1 σ ω ∂P = 0 := (integral_stoppedValue_eq hK1 hσ hle).trans (hz hI0 hK1e)
  have i3 : ∫ ω, stoppedValue K3 σ ω ∂P = 0 := (integral_stoppedValue_eq hK3 hσ hle).trans (hz hI0 hK3e)
  have i2 : ∫ ω, K2 t ω ∂P = 0 := (integral_good_eq hK2 t).trans (hz hJ0 hK2e)
  have hab : Integrable (fun ω ↦ a ω * J t ω) P := ha2.integrable_mul hb2
  have hac : Integrable (fun ω ↦ a ω * c ω) P := ha2.integrable_mul hc2
  have i4 : ∫ ω, a ω * J t ω ∂P = ∫ ω, a ω * c ω ∂P :=
    integral_mul_stoppedValue hJg.1 hJg.2.1 hJg.2.2 hσ hle hb2
      (measurable_stoppedValue hI.prog hσ).stronglyMeasurable ha2
  have hsq : Integrable (fun ω ↦ (a ω - J t ω) ^ 2) P := (ha2.sub hb2).integrable_sq
  have hpt : (fun ω ↦ (a ω - J t ω) ^ 2) =ᵐ[P] fun ω ↦ stoppedValue K1 σ ω + K2 t ω -
      2 * stoppedValue K3 σ ω - 2 * (a ω * J t ω - a ω * c ω) := by
    filter_upwards [e1, e2, e3] with ω h1 h2 h3
    rw [h1, h2, h3]
    ring
  have hI2 : ∫ ω, (a ω - J t ω) ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hpt,
      integral_sub (f := fun ω ↦ stoppedValue K1 σ ω + K2 t ω - 2 * stoppedValue K3 σ ω)
        (g := fun ω ↦ 2 * (a ω * J t ω - a ω * c ω)) ((hU1.add hU2).sub (hU3.const_mul 2))
        ((hab.sub hac).const_mul 2),
      integral_sub (f := fun ω ↦ stoppedValue K1 σ ω + K2 t ω) (g := fun ω ↦ 2 * stoppedValue K3 σ ω)
        (hU1.add hU2) (hU3.const_mul 2),
      integral_add (f := stoppedValue K1 σ) (g := K2 t) hU1 hU2, integral_const_mul, integral_const_mul,
      integral_sub (f := fun ω ↦ a ω * J t ω) (g := fun ω ↦ a ω * c ω) hab hac, i1, i2, i3, i4]
    ring
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hsq).mp hI2
  filter_upwards [h0] with ω h
  have : (a ω - J t ω) ^ 2 = 0 := h
  have : a ω = J t ω := by nlinarith [sq_nonneg (a ω - J t ω)]
  exact this

theorem tpm_eq_restrict (P : Measure Ω) [SFinite P] (S : Set ℝ) :
    tpm P S = (volume.prod P).restrict (S ×ˢ Set.univ) := by
  rw [tpm, ← Measure.prod_restrict, Measure.restrict_univ]

/-- `H²` integrals depend on the integrand only up to product-null sets. -/
theorem IsH2Int.congr_integrand [Fintype κ] [SFinite P] {f g : κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hI : IsH2Int P ℱ W f I) (h : vecOf f =ᵐ[tpm P (Set.Ici 0)] vecOf g) : IsH2Int P ℱ W g I where
  prog := hI.prog
  cont := hI.cont
  approx φ X hX t := by
    refine (hI.approx φ X hX t).trans_eq (eLpNorm_congr_ae ?_)
    rw [vecOf_sub, vecOf_sub]
    have h' : vecOf f =ᵐ[tpm P (Set.Icc 0 t)] vecOf g := by
      rw [tpm_eq_restrict] at h ⊢
      exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Set.Icc_subset_Ici_self le_rfl) h
    filter_upwards [h'] with p hp
    simp [hp]

/-- Simple integrals are `H²` integrals. -/
theorem IsH2Int.eq_simple [Fintype κ] (hW : IsBrownianFamily P ℱ W) {φ : κ → ℝ≥0 → Ω → ℝ}
    {I S : ℝ≥0 → Ω → ℝ} (hI : IsH2Int P ℱ W φ I) (hS : IsSimpleInt ℱ W φ S) : ∀ᵐ ω ∂P, ∀ t, I t ω = S t ω := by
  refine indist_of_ae_eq (fun t ↦ ?_) hI.cont (hS.cont hW)
  have h := hI.approx φ S hS t
  have h0 : vecOf (φ - φ) = 0 := by
    funext p
    simp only [vecOf, sub_self, Pi.zero_apply]
    rfl
  rw [h0, eLpNorm_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff (by norm_num)] at h
  filter_upwards [h] with ω hω
  simpa [sub_eq_zero] using hω

theorem dyadicGrid_cellIdx_le (m : ℕ) (s : ℝ≥0) : dyadicGrid m (cellIdx m s) ≤ s := by
  rcases (zero_le : (0 : ℝ≥0) ≤ s).eq_or_lt with h | h
  · subst h
    rw [cellIdx_zero, dyadicGrid_zero]
  · exact (cellIdx_spec m h).1.le

theorem stepProc_vanish {m N : ℕ} {ξ : ℕ → κ → Ω → ℝ} (hz : ∀ k, N ≤ k → ∀ i ω, ξ k i ω = 0) (i : κ) {s : ℝ≥0}
    (ω : Ω) (hs : dyadicGrid m N < s) : stepProc m ξ i s ω = 0 := by
  have h0 : 0 < s := (zero_le : (0 : ℝ≥0) ≤ _).trans_lt hs
  have h1 := (cellIdx_spec m h0).2
  have : N < cellIdx m s + 1 := (dyadicGrid_lt_iff m _ _).mp (hs.trans_le h1)
  exact hz _ (Nat.lt_succ_iff.mp this) i ω

theorem measurable_comp_nat {β : Type*} [MeasurableSpace β] (F : ℕ → β → ℝ) (hF : ∀ k, Measurable (F k))
    {α : Type*} [MeasurableSpace α] {c : α → ℕ} (hc : Measurable c) {g : α → β} (hg : Measurable g) :
    Measurable fun a ↦ F (c a) (g a) :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × β ↦ F q.1 q.2) hF).comp (hc.prodMk hg)

/-- Coefficients cut at time `t`. -/
noncomputable def cutCoeff (m : ℕ) (t : ℝ≥0) (ξ : ℕ → κ → Ω → ℝ) (i : κ) (k : ℕ) (ω : Ω) : ℝ :=
  if dyadicGrid m k ≤ t then ξ k i ω else 0

theorem isStronglyProgressive_stepProc {m : ℕ} {ξ : ℕ → κ → Ω → ℝ}
    (hm : ∀ k i, Measurable[ℱ (dyadicGrid m k)] (ξ k i)) (i : κ) : IsStronglyProgressive ℱ (stepProc m ξ i) := by
  intro t
  have hF : ∀ k, Measurable[ℱ t] (cutCoeff m t ξ i k) := by
    intro k
    by_cases hk : dyadicGrid m k ≤ t
    · have e : cutCoeff m t ξ i k = ξ k i := funext fun ω ↦ by simp only [cutCoeff, hk, ↓reduceIte]
      rw [e]
      exact (hm k i).mono (ℱ.mono hk) le_rfl
    · have e : cutCoeff m t ξ i k = fun _ ↦ 0 := funext fun ω ↦ by simp only [cutCoeff, hk, ↓reduceIte]
      rw [e]
      exact measurable_const
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (ℱ t)] fun p : Set.Iic t × Ω ↦ cellIdx m p.1 :=
    (measurable_cellIdx m).comp (measurable_subtype_coe.comp measurable_fst)
  have hsnd : @Measurable (Set.Iic t × Ω) Ω (Subtype.instMeasurableSpace.prod (ℱ t)) (ℱ t) fun p ↦ p.2 :=
    measurable_snd
  have hG : Measurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      fun p : Set.Iic t × Ω ↦ cutCoeff m t ξ i (cellIdx m p.1) p.2 :=
    @measurable_comp_nat Ω (ℱ t) (cutCoeff m t ξ i) hF (Set.Iic t × Ω) (Subtype.instMeasurableSpace.prod (ℱ t))
      _ hfst _ hsnd
  have heq : (fun p : Set.Iic t × Ω ↦ stepProc m ξ i p.1 p.2) =
      fun p ↦ cutCoeff m t ξ i (cellIdx m p.1) p.2 := by
    funext p
    simp only [stepProc, cutCoeff, (dyadicGrid_cellIdx_le m p.1).trans p.1.2, ↓reduceIte]
  rw [heq]
  exact hG.stronglyMeasurable

/-- Simple integrands are `H²`. -/
theorem IsSimple.isH2 [Fintype κ] [IsFiniteMeasure P] {m N : ℕ} {ξ : ℕ → κ → Ω → ℝ} (h : IsSimple ℱ m N ξ) :
    IsH2 ℱ P (stepProc m ξ) (dyadicGrid m N) := by
  obtain ⟨⟨hm, C, hC⟩, hz⟩ := h
  refine ⟨fun i ↦ ?_, fun i s ω hs ↦ stepProc_vanish hz i ω hs, ?_⟩
  · exact isStronglyProgressive_stepProc hm i
  · have hb : ∀ p : ℝ × Ω, ENNReal.ofReal (∑ i, stepProc m ξ i p.1.toNNReal p.2 ^ 2) ≤
        (Set.Iic (dyadicGrid m N : ℝ) ×ˢ Set.univ).indicator
          (fun _ ↦ ENNReal.ofReal (Fintype.card κ * C ^ 2)) p := by
      intro p
      by_cases hp : p.1 ≤ dyadicGrid m N
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hp, Set.mem_univ p.2⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ∑ i, stepProc m ξ i p.1.toNNReal p.2 ^ 2 ≤ ∑ _i : κ, C ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hC _ i _) 2
          _ = Fintype.card κ * C ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      · rw [Set.indicator_of_notMem (fun h ↦ hp (Set.mem_prod.mp h).1)]
        push Not at hp
        have hlt : dyadicGrid m N < p.1.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hp
        simp [stepProc_vanish hz _ p.2 hlt]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
    rw [lintegral_indicator_const (measurableSet_Iic.prod MeasurableSet.univ), tpm, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

end QD.ItoIntegralExists
