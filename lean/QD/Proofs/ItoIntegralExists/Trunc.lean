module

public import QD.Proofs.ItoIntegralExists.Energy
public import QD.Proofs.ItoIntegralExists.Dyadic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Probability.Process.LocalProperty

/-!
# Localizing times for the Itô integral

For a progressive integrand `b`, `L_s = ∫₀ˢ ∑ bᵢ²` (in `[0, ∞]`), the truncation `b' = b 1_{L < ∞}` (equal to `b` when `b` is locally
square integrable), and `A_t = ∫₀ᵗ ∑ b'ᵢ²`, which is monotone and right-continuous in `t` for every `ω`. The hitting times
`hit c = inf {t : A_t ≥ c}` satisfy `hit c ≤ t ↔ c ≤ A_t`, hence are stopping times, and `θ n = hit (n+1) ∧ (n+1)` is a localizing
sequence along which `A ≤ n + 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

/-- `∫₀ˢ u` in `[0, ∞]`. -/
noncomputable def lint {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ r in Set.Icc (0 : ℝ) s, ENNReal.ofReal (u r.toNNReal ω)

theorem measurable_lint_aux {Ω : Type*} {m : MeasurableSpace Ω} {u : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hu : Measurable fun p : Set.Iic t × Ω ↦ u p.1 p.2) :
    Measurable fun p : Set.Iic t × Ω ↦ lint u p.1 p.2 := by
  have hF : Measurable fun q : (Set.Iic t × Ω) × ℝ ↦ ENNReal.ofReal (u (min q.2.toNNReal t) q.1.2) :=
    (hu.comp ((Measurable.subtype_mk (f := fun q : (Set.Iic t × Ω) × ℝ ↦ min q.2.toNNReal t)
      (h := fun _ ↦ min_le_right _ _) (measurable_snd.real_toNNReal.min measurable_const)).prodMk
      (measurable_snd.comp measurable_fst))).ennreal_ofReal
  have hS : MeasurableSet {q : (Set.Iic t × Ω) × ℝ | q.2 ∈ Set.Icc (0 : ℝ) ((q.1.1 : ℝ≥0) : ℝ)} :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_fst))))
  have h := (hF.indicator hS).lintegral_prod_right' (ν := volume)
  convert h using 1
  funext p
  rw [lint, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ Set.Icc (0 : ℝ) ((p.1 : ℝ≥0) : ℝ)
  · have hmin : min r.toNNReal t = r.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (by exact_mod_cast p.1.2)))
    rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (p, r) ∈ _ from hr), hmin]
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show (p, r) ∉ _ from hr)]

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem measurable_lint_progressive {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) (t : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (ℱ t)] fun p : Set.Iic t × Ω ↦ lint u p.1 p.2 :=
  measurable_lint_aux (m := ℱ t) (hu t).measurable

theorem measurable_lint_at_aux {m : MeasurableSpace Ω} {u : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (h : Measurable fun p : Set.Iic t × Ω ↦ lint u p.1 p.2) : Measurable (lint u t) :=
  h.comp ((measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t))).prodMk measurable_id)

theorem measurable_lint_at {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) (t : ℝ≥0) :
    Measurable[ℱ t] (lint u t) :=
  measurable_lint_at_aux (m := ℱ t) (measurable_lint_progressive hu t)

/-- `∑ᵢ bᵢ²`. -/
noncomputable def sqSum [Fintype κ] (b : κ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ i, b i s ω ^ 2

/-- The truncated integrand `b 1_{L < ∞}`. -/
noncomputable def trunc [Fintype κ] (b : κ → ℝ≥0 → Ω → ℝ) (i : κ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if lint (sqSum b) s ω < ⊤ then b i s ω else 0

/-- `A_t = ∫₀ᵗ ∑ b'ᵢ²`. -/
noncomputable def Afun [Fintype κ] (b : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := lint (sqSum (trunc b)) t ω

variable [Fintype κ] {b : κ → ℝ≥0 → Ω → ℝ}

theorem sqSum_nonneg (b : κ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : 0 ≤ sqSum b s ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem progressive_sqSum (hb : ∀ i, IsStronglyProgressive ℱ (b i)) : IsStronglyProgressive ℱ (sqSum b) := by
  intro t
  have : Measurable[Subtype.instMeasurableSpace.prod (ℱ t)] fun p : Set.Iic t × Ω ↦ ∑ i, b i p.1 p.2 ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ (hb i t).measurable.pow_const 2
  exact this.stronglyMeasurable

theorem progressive_trunc (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (i : κ) :
    IsStronglyProgressive ℱ (trunc b i) := by
  intro t
  have hS : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
      {p : Set.Iic t × Ω | lint (sqSum b) p.1 p.2 < ⊤} :=
    measurableSet_lt (measurable_lint_progressive (progressive_sqSum hb) t) measurable_const
  have := (hb i t).indicator hS
  convert this using 1
  funext p
  simp only [trunc, Set.indicator, Set.mem_ofPred_eq]

theorem sqSum_trunc_le (b : κ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : sqSum (trunc b) s ω ≤ sqSum b s ω := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [trunc]
  split_ifs <;> simp [sq_nonneg]

theorem measurable_Afun (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (t : ℝ≥0) : Measurable[ℱ t] (Afun b t) :=
  measurable_lint_at (progressive_sqSum (progressive_trunc hb)) t

theorem Afun_mono (b : κ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone fun t ↦ Afun b t ω :=
  fun _ _ hst ↦ lintegral_mono_set (Set.Icc_subset_Icc_right (by exact_mod_cast hst))

theorem Afun_le_lint (b : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : Afun b t ω ≤ lint (sqSum b) t ω :=
  lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (sqSum_trunc_le b _ ω)

theorem Afun_zero (b : κ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Afun b 0 ω = 0 :=
  setLIntegral_measure_zero _ _ (by simp)

theorem measurable_section {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive ℱ u) (ω : Ω) :
    Measurable fun r : ℝ ↦ u r.toNNReal ω :=
  (measurable_toNNReal_uncurry hu).comp (measurable_id.prodMk measurable_const)

theorem exists_finite_after (b : κ → ℝ≥0 → Ω → ℝ) (ω : Ω) {t₀ : ℝ≥0} (h : Afun b t₀ ω < ⊤) :
    ∃ t₁, t₀ < t₁ ∧ Afun b t₁ ω < ⊤ := by
  by_cases hL : ∃ t₁, t₀ < t₁ ∧ lint (sqSum b) t₁ ω < ⊤
  · obtain ⟨t₁, h1, h2⟩ := hL
    exact ⟨t₁, h1, (Afun_le_lint b t₁ ω).trans_lt h2⟩
  · have hL' : ∀ t₁, t₀ < t₁ → ¬ lint (sqSum b) t₁ ω < ⊤ := fun t₁ h1 h2 ↦ hL ⟨t₁, h1, h2⟩
    refine ⟨t₀ + 1, lt_add_one t₀, ?_⟩
    have hz : Set.EqOn (fun r : ℝ ↦ ENNReal.ofReal (sqSum (trunc b) r.toNNReal ω)) (fun _ ↦ 0)
        (Set.Ioc (t₀ : ℝ) ((t₀ + 1 : ℝ≥0) : ℝ)) := by
      intro r hr
      have hlt : t₀ < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.mpr hr.1
      simp [sqSum, trunc, hL' _ hlt]
    have hle : ((t₀ : ℝ≥0) : ℝ) ≤ ((t₀ + 1 : ℝ≥0) : ℝ) := by exact_mod_cast (lt_add_one t₀).le
    rw [Afun, lint, ← Set.Icc_union_Ioc_eq_Icc (NNReal.coe_nonneg t₀) hle,
      lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr fun r h1 h2 ↦ absurd h1.2 (not_le.mpr h2.1)),
      setLIntegral_congr_fun measurableSet_Ioc hz, lintegral_zero, add_zero]
    exact h

theorem integrableOn_of_Afun (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (ω : Ω) {t : ℝ≥0}
    (h : Afun b t ω < ⊤) : IntegrableOn (fun r : ℝ ↦ sqSum (trunc b) r.toNNReal ω) (Set.Icc 0 t) := by
  refine ⟨(measurable_section (progressive_sqSum (progressive_trunc hb)) ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦ sqSum_nonneg _ _ _)]
  exact h

theorem Afun_eq_ofReal (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (ω : Ω) {t : ℝ≥0} (h : Afun b t ω < ⊤) :
    Afun b t ω = ENNReal.ofReal (∫ r in (0 : ℝ)..t, sqSum (trunc b) r.toNNReal ω) := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_of_Afun hb ω h)
      (Eventually.of_forall fun r ↦ sqSum_nonneg _ _ _)]
  rfl

/-- `A` is right-continuous. -/
theorem continuousWithinAt_Afun (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (ω : Ω) (t₀ : ℝ≥0) :
    ContinuousWithinAt (fun t ↦ Afun b t ω) (Set.Ici t₀) t₀ := by
  by_cases h : Afun b t₀ ω = ⊤
  · rw [ContinuousWithinAt, h]
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    exact (top_le_iff.mp (h ▸ Afun_mono b ω ht)).symm
  · obtain ⟨t₁, h1, h2⟩ := exists_finite_after b ω (lt_top_iff_ne_top.mpr h)
    have hint : IntegrableOn (fun r : ℝ ↦ sqSum (trunc b) r.toNNReal ω) (Set.uIcc 0 (t₁ : ℝ)) := by
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t₁)]
      exact integrableOn_of_Afun hb ω h2
    have hon := intervalIntegral.continuousOn_primitive_interval hint
    have hcont : ContinuousOn (fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ r in (0 : ℝ)..t, sqSum (trunc b) r.toNNReal ω))
        (Set.Iic t₁) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hon.comp NNReal.continuous_coe.continuousOn
        fun t ht ↦ Set.mem_uIcc.mpr (Or.inl ⟨NNReal.coe_nonneg t, by exact_mod_cast ht⟩))
    have heq : ∀ t ∈ Set.Iic t₁, Afun b t ω =
        ENNReal.ofReal (∫ r in (0 : ℝ)..t, sqSum (trunc b) r.toNNReal ω) :=
      fun t ht ↦ Afun_eq_ofReal hb ω ((Afun_mono b ω ht).trans_lt h2)
    refine (hcont.continuousAt (Iic_mem_nhds h1)).continuousWithinAt.congr_of_eventuallyEq ?_ (heq t₀ h1.le)
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds h1)] with t ht using heq t ht

/-- The hitting time `inf {t : A_t ≥ c}`. -/
noncomputable def hit (b : κ → ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if ∃ t, c ≤ Afun b t ω then ((sInf {t | c ≤ Afun b t ω} : ℝ≥0) : WithTop ℝ≥0) else ⊤

theorem hit_le_iff (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {c : ℝ≥0∞} {ω : Ω} {t : ℝ≥0} :
    hit b c ω ≤ t ↔ c ≤ Afun b t ω := by
  unfold hit
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    constructor
    · intro hle
      have hmem : c ≤ Afun b (sInf {t | c ≤ Afun b t ω}) ω := by
        have hcw : Tendsto (fun t ↦ Afun b t ω) (𝓝[>] (sInf {t | c ≤ Afun b t ω}))
            (𝓝 (Afun b (sInf {t | c ≤ Afun b t ω}) ω)) :=
          (continuousWithinAt_Afun hb ω _).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
        refine ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
        obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt h hs
        exact le_trans hr (Afun_mono b ω hrs.le)
      exact hmem.trans (Afun_mono b ω hle)
    · intro hc
      exact csInf_le (OrderBot.bddBelow _) hc
  · constructor
    · intro h'
      exact absurd h' (WithTop.not_top_le_coe t)
    · intro hc
      exact absurd ⟨t, hc⟩ h

theorem isStoppingTime_hit (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (c : ℝ≥0∞) : IsStoppingTime ℱ (hit b c) := by
  intro t
  have : {ω | hit b c ω ≤ t} = {ω | c ≤ Afun b t ω} := Set.ext fun ω ↦ hit_le_iff hb
  rw [this]
  exact measurableSet_le measurable_const (measurable_Afun hb t)

theorem lt_hit_iff (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {c : ℝ≥0∞} {ω : Ω} {t : ℝ≥0} :
    (t : WithTop ℝ≥0) < hit b c ω ↔ Afun b t ω < c := by
  rw [← not_le, hit_le_iff hb, not_le]

theorem hit_mono (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {c c' : ℝ≥0∞} (hc : c ≤ c') (ω : Ω) :
    hit b c ω ≤ hit b c' ω := by
  cases h : hit b c' ω
  · exact le_top
  · rename_i t
    exact (hit_le_iff hb).mpr (hc.trans ((hit_le_iff hb).mp (le_of_eq h)))

theorem setLIntegral_Ico_le {F : ℝ → ℝ≥0∞} {x : ℝ} {c : ℝ≥0∞}
    (h : ∀ t, 0 ≤ t → t < x → ∫⁻ r in Set.Icc 0 t, F r ≤ c) : ∫⁻ r in Set.Ico 0 x, F r ≤ c := by
  by_cases hx : 0 < x
  · have hU : Set.Ico 0 x = ⋃ n : ℕ, Set.Icc 0 (x - 1 / ((n : ℝ) + 1)) := by
      ext r
      simp only [Set.mem_Ico, Set.mem_iUnion, Set.mem_Icc]
      constructor
      · rintro ⟨h0, hr⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
        exact ⟨n, h0, by linarith⟩
      · rintro ⟨n, h0, hr⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨h0, by linarith⟩
    have hmono : Monotone fun n : ℕ ↦ Set.Icc (0 : ℝ) (x - 1 / ((n : ℝ) + 1)) := by
      intro n m hnm
      refine Set.Icc_subset_Icc_right (sub_le_sub_left ?_ x)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    rw [← withDensity_apply F measurableSet_Ico, hU, hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    rw [withDensity_apply F measurableSet_Icc]
    by_cases hn : 0 ≤ x - 1 / ((n : ℝ) + 1)
    · have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact h _ hn (by linarith)
    · rw [Set.Icc_eq_empty (by linarith)]
      simp
  · rw [Set.Ico_eq_empty (by linarith)]
    simp

theorem Afun_le_of_le_hit (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {c : ℝ≥0∞} {ω : Ω} {u : ℝ≥0}
    (hu : (u : WithTop ℝ≥0) ≤ hit b c ω) : Afun b u ω ≤ c := by
  rw [Afun, lint, setLIntegral_congr Ico_ae_eq_Icc.symm]
  refine setLIntegral_Ico_le fun t ht0 htu ↦ ?_
  have h1 : ((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) < hit b c ω :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ((Real.toNNReal_lt_iff_lt_coe ht0).mpr htu)) hu
  have h2 := (lt_hit_iff hb).mp h1
  rw [Afun, lint, Real.coe_toNNReal _ ht0] at h2
  exact h2.le

/-- The localizing times `θ n = hit (n+1) ∧ (n+1)`. -/
noncomputable def theta (b : κ → ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min (hit b ((n : ℝ≥0∞) + 1) ω) (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)

theorem isStoppingTime_theta (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (n : ℕ) :
    IsStoppingTime ℱ (theta b n) :=
  (isStoppingTime_hit hb _).min_const _

theorem theta_le (b : κ → ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : theta b n ω ≤ (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) :=
  min_le_right _ _

theorem bot_lt_theta (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (n : ℕ) (ω : Ω) : ⊥ < theta b n ω := by
  refine lt_min ?_ ?_
  · change ((0 : ℝ≥0) : WithTop ℝ≥0) < _
    rw [lt_hit_iff hb, Afun_zero]
    positivity
  · change ((0 : ℝ≥0) : WithTop ℝ≥0) < _
    exact WithTop.coe_lt_coe.mpr (by positivity)

theorem theta_mono (hb : ∀ i, IsStronglyProgressive ℱ (b i)) (ω : Ω) : Monotone fun n ↦ theta b n ω :=
  fun n m h ↦ min_le_min (hit_mono hb (by gcongr) ω) (WithTop.coe_le_coe.mpr (by gcongr))

theorem Afun_le_of_le_theta (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {n : ℕ} {ω : Ω} {u : ℝ≥0}
    (hu : (u : WithTop ℝ≥0) ≤ theta b n ω) : Afun b u ω ≤ (n : ℝ≥0∞) + 1 :=
  Afun_le_of_le_hit hb (hu.trans (min_le_left _ _))

/-! ### Locally square integrable paths -/

theorem lint_lt_top_of_good {ω : Ω} (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    (t : ℝ≥0) : lint (sqSum b) t ω < ⊤ := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ sqSum b s.toNNReal ω) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ : Finset κ) fun i _ ↦ hg i t
    simp only [Finset.sum_fn] at this
    simpa [sqSum] using this
  have hI : IntegrableOn (fun s : ℝ ↦ sqSum b s.toNNReal ω) (Set.Icc 0 t) := by
    have h := (intervalIntegrable_iff' (by simp)).mp hint
    rwa [Set.uIcc_of_le (NNReal.coe_nonneg t)] at h
  exact hI.lintegral_lt_top

theorem trunc_eq_of_good {ω : Ω} (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    (i : κ) (s : ℝ≥0) : trunc b i s ω = b i s ω := by
  simp [trunc, lint_lt_top_of_good hg s]

theorem tendsto_theta_of_good (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    Tendsto (fun n ↦ theta b n ω) atTop (𝓝 ⊤) := by
  rw [WithTop.tendsto_nhds_top_iff]
  intro T
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ((Afun_le_lint b T ω).trans_lt (lint_lt_top_of_good hg T)).ne
  obtain ⟨N', hN'⟩ := exists_nat_gt T
  filter_upwards [eventually_ge_atTop (max N N')] with n hn
  refine lt_min ((lt_hit_iff hb).mpr (hN.trans_le ?_)) (WithTop.coe_lt_coe.mpr ?_)
  · have : N ≤ n := (le_max_left _ _).trans hn
    calc (N : ℝ≥0∞) ≤ n := by exact_mod_cast this
      _ ≤ n + 1 := le_self_add
  · have : N' ≤ n := (le_max_right _ _).trans hn
    calc T < N' := hN'
      _ ≤ n := by exact_mod_cast this
      _ ≤ n + 1 := le_self_add

theorem isLocalizingSequence_theta (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) :
    IsLocalizingSequence ℱ (theta b) P where
  isStoppingTime := isStoppingTime_theta hb
  tendsto_top := by filter_upwards [hint] with ω hω using tendsto_theta_of_good hb hω
  mono := ae_of_all _ fun ω ↦ theta_mono hb ω

end QD.ItoIntegralExists
