module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.ItoIsometry
public import QD.Lib.ItoTools
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convergence of Itô integrals with a common square-integrable dominator (proof of Lemma 6.7)

If the integrands converge pointwise, with squares of the differences at most `4 g` where `∫₀ᵗ g < ∞` almost surely, then
along a subsequence the integrals converge almost surely at each time: localization, the Itô isometry and dominated
convergence.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace QD.M2Schatten

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The paths of a progressive process are measurable. -/
lemma measurable_path {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u) (ω : Ω) :
    StronglyMeasurable fun t : ℝ≥0 => u t ω := by
  have h : ∀ k : ℕ, StronglyMeasurable fun t : ℝ≥0 => u (min t k) ω := by
    intro k
    let : MeasurableSpace Ω := ℱ k
    have hm : Measurable fun t : ℝ≥0 => ((⟨min t k, min_le_right _ _⟩ : Set.Iic (k : ℝ≥0)), ω) :=
      Measurable.prodMk ((measurable_id.min measurable_const).subtype_mk) measurable_const
    exact (hu k).comp_measurable hm
  refine stronglyMeasurable_of_tendsto atTop h (tendsto_pi_nhds.2 fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
  have : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
  rw [min_eq_left this]

/-- The integral over `A ⊆ (0, t]` is at most `c` if the integral over `(0, u]` is at most `c` for every `u ∈ A`. -/
lemma lintegral_le_of_forall_mem (g : ℝ → ℝ≥0∞) (A : Set ℝ) (t : ℝ) (c : ℝ≥0∞) (hA : A ⊆ Set.Ioc 0 t)
    (h : ∀ u ∈ A, ∫⁻ r in Set.Ioc 0 u, g r ≤ c) : ∫⁻ s in A, g s ≤ c := by
  rcases A.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hbdd : BddAbove A := ⟨t, fun s hs => (hA hs).2⟩
  obtain ⟨u, hu, htend, humem⟩ := exists_seq_tendsto_sSup hne hbdd
  have hsub : A ⊆ Set.Ioc 0 (sSup A) := fun s hs => ⟨(hA hs).1, le_csSup hbdd hs⟩
  refine (lintegral_mono_set hsub).trans ?_
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
  have hU : Set.Ioo 0 (sSup A) ⊆ ⋃ k, Set.Ioc 0 (u k) := by
    intro s hs
    obtain ⟨k, hk⟩ := (htend.eventually (lt_mem_nhds hs.2)).exists
    exact Set.mem_iUnion.2 ⟨k, hs.1, hk.le⟩
  have hd : Directed (· ⊆ ·) fun k => Set.Ioc (0 : ℝ) (u k) :=
    Monotone.directed_le fun a b hab => Set.Ioc_subset_Ioc_right (hu hab)
  refine (lintegral_mono_set hU).trans ?_
  rw [setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun k => h _ (humem k)

/-- The integral of `g` over the times where the integral up to then is below `c` is at most `c`. -/
lemma lintegral_below_le (g : ℝ → ℝ≥0∞) (t : ℝ) (c : ℝ≥0∞) :
    ∫⁻ s in {s | (∫⁻ r in Set.Ioc 0 s, g r) < c} ∩ Set.Ioc 0 t, g s ≤ c := by
  set S := {s | (∫⁻ r in Set.Ioc 0 s, g r) < c} ∩ Set.Ioc 0 t with hS
  refine lintegral_le_of_forall_mem g S t c (fun s hs => hs.2) fun u hu => hu.1.le

variable {κ : Type} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}

/-- The localizing stopping time: a nondecreasing continuous adapted process reaching the level `c`. -/
lemma exists_hitting {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable[ℱ t] (Y t)) (hc : ∀ ω, Continuous fun t => Y t ω)
    (hm : ∀ ω, Monotone fun t => Y t ω) (c : ℝ) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧ ∀ ω (t : ℝ≥0), τ ω ≤ t ↔ c ≤ Y t ω := by
  classical
  let τ : Ω → WithTop ℝ≥0 := fun ω =>
    if ∃ t, c ≤ Y t ω then ((sInf {t | c ≤ Y t ω} : ℝ≥0) : WithTop ℝ≥0) else ⊤
  have key : ∀ ω (t : ℝ≥0), τ ω ≤ t ↔ c ≤ Y t ω := by
    intro ω t
    by_cases h : ∃ t, c ≤ Y t ω
    · simp only [τ, ite_eq_left h, WithTop.coe_le_coe]
      have hcl : IsClosed {t | c ≤ Y t ω} := isClosed_le continuous_const (hc ω)
      have hmem := hcl.csInf_mem h (OrderBot.bddBelow _)
      exact ⟨fun hle => le_trans hmem (hm ω hle), fun hle => csInf_le (OrderBot.bddBelow _) hle⟩
    · simp only [τ, ite_eq_right h, top_le_iff, WithTop.coe_ne_top, false_iff]
      exact fun hle => h ⟨t, hle⟩
  refine ⟨τ, fun t => ?_, key⟩
  have e : {ω | τ ω ≤ (t : WithTop ℝ≥0)} = {ω | c ≤ Y t ω} := Set.ext fun ω => key ω t
  change MeasurableSet[ℱ t] {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  rw [e]
  exact measurableSet_le measurable_const (hY t)

/-- Localization of a dominator: a stopping time up to which `∫ g ≤ c`, and which exceeds `T` when `∫₀ᵀ g < c`. -/
lemma exists_localizing {g : ℝ≥0 → Ω → ℝ} (hg : IsStronglyProgressive ℱ g) (hg0 : ∀ s ω, 0 ≤ g s ω)
    (hgi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume 0 t)
    {c : ℝ} (hc : 0 < c) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ s in Set.Ioc (0 : ℝ) T, {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω}.indicator
          (fun s => ENNReal.ofReal (g s.toNNReal ω)) s) ≤ ENNReal.ofReal c ∧
      ((∫ s in (0 : ℝ)..T, g s.toNNReal ω) < c → (T : WithTop ℝ≥0) < τ ω) := by
  set G : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω => ∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω) with hG
  set b : ℝ≥0∞ := ENNReal.ofReal (c + 1) with hb
  set g' : ℝ≥0 → Ω → ℝ := fun s ω => if G s ω < b then g s ω else 0 with hg'
  -- joint measurability of the running integral
  have hGm : ∀ T : ℝ≥0, Measurable[Subtype.instMeasurableSpace.prod (ℱ T)]
      fun p : Set.Iic T × Ω => G p.1 p.2 := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    have hF : Measurable fun q : (Set.Iic T × Ω) × ℝ => g (min q.2.toNNReal T) q.1.2 := by
      have hm : Measurable fun q : (Set.Iic T × Ω) × ℝ =>
          ((⟨min q.2.toNNReal T, min_le_right _ _⟩ : Set.Iic T), q.1.2) :=
        Measurable.prodMk (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk)
          (measurable_snd.comp measurable_fst)
      exact ((hg T).comp_measurable hm).measurable
    have hset : MeasurableSet {q : (Set.Iic T × Ω) × ℝ | 0 < q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_subtype_coe.comp
          (measurable_fst.comp measurable_fst)).coe_nnreal_real)
    have h := Measurable.lintegral_prod_right' (ν := volume)
      ((ENNReal.measurable_ofReal.comp hF).indicator hset)
    have e : (fun p : Set.Iic T × Ω => G p.1 p.2) = fun p => ∫⁻ r,
        {q : (Set.Iic T × Ω) × ℝ | 0 < q.2 ∧ q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)}.indicator
          (ENNReal.ofReal ∘ fun q => g (min q.2.toNNReal T) q.1.2) (p, r) := by
      funext p
      simp only [hG]
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Set.Ioc (0 : ℝ) (p.1 : ℝ≥0)
      · have hle : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans p.1.2
        rw [Set.indicator_of_mem hr, Set.indicator_of_mem (by exact hr), Function.comp_apply, min_eq_left hle]
      · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (by exact hr)]
    rw [e]
    exact h
  have hg'p : IsStronglyProgressive ℱ g' := by
    intro T
    let : MeasurableSpace Ω := ℱ T
    exact (Measurable.ite (measurableSet_lt (hGm T) measurable_const) (hg T).measurable
      measurable_const).stronglyMeasurable
  have hg'0 : ∀ s ω, 0 ≤ g' s ω := fun s ω => by
    simp only [hg']
    split_ifs
    exacts [hg0 _ _, le_rfl]
  have hm' : ∀ ω, Measurable fun s : ℝ => g' s.toNNReal ω := fun ω =>
    (measurable_path hg'p ω).measurable.comp measurable_real_toNNReal
  have hle : ∀ ω (t : ℝ), ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (g' s.toNNReal ω) ≤ b := by
    intro ω t
    set A := {s : ℝ | (∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω)) < b} with hA
    have hAm : MeasurableSet A := by
      have : Monotone fun s : ℝ => ∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω) :=
        fun x y hxy => lintegral_mono_set (Set.Ioc_subset_Ioc_right hxy)
      exact measurableSet_lt this.measurable measurable_const
    have h := lintegral_below_le (fun r => ENNReal.ofReal (g r.toNNReal ω)) t b
    rw [← hA, ← Measure.restrict_restrict hAm, ← lintegral_indicator hAm] at h
    refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_) h
    have e : G s.toNNReal ω = ∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω) := by
      simp only [hG, Real.coe_toNNReal s hs.1.le]
    by_cases hsA : s ∈ A
    · rw [Set.indicator_of_mem hsA]
      simp only [hg', e]
      rw [ite_eq_left (show (∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω)) < b from hsA)]
    · rw [Set.indicator_of_notMem hsA]
      simp only [hg', e]
      rw [ite_eq_right (show ¬(∫⁻ r in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (g r.toNNReal ω)) < b from hsA),
        ENNReal.ofReal_zero]
  have hint0 : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun s : ℝ => g' s.toNNReal ω) volume 0 t := by
    intro ω t ht
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine ⟨(hm' ω).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => hg'0 _ _)]
    exact (hle ω t).trans_lt ENNReal.ofReal_lt_top
  have hint : ∀ ω (x y : ℝ), IntervalIntegrable (fun s : ℝ => g' s.toNNReal ω) volume x y := by
    intro ω
    have h : ∀ x : ℝ, IntervalIntegrable (fun s : ℝ => g' s.toNNReal ω) volume 0 x := by
      intro x
      rcases le_total 0 x with hx | hx
      · exact hint0 ω x hx
      refine (intervalIntegrable_const (c := g' 0 ω)).congr fun s hs => ?_
      rw [Set.uIoc_of_ge hx] at hs
      simp only [Real.toNNReal_of_nonpos hs.2]
    exact fun x y => (h x).symm.trans (h y)
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in (0 : ℝ)..t, g' s.toNNReal ω with hY
  have hYm : ∀ t, Measurable[ℱ t] (Y t) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    have hF : Measurable fun q : Ω × ℝ => g' (min q.2.toNNReal t) q.1 := by
      have hm : Measurable fun q : Ω × ℝ => ((⟨min q.2.toNNReal t, min_le_right _ _⟩ : Set.Iic t), q.1) :=
        Measurable.prodMk (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk)
          measurable_fst
      exact ((hg'p t).comp_measurable hm).measurable
    have h := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) t))
      hF.stronglyMeasurable
    have e : Y t = fun ω => ∫ s in Set.Ioc (0 : ℝ) t, g' (min s.toNNReal t) ω := by
      funext ω
      simp only [hY]
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
    rw [e]
    exact h.measurable
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
    (intervalIntegral.continuous_primitive (hint ω) 0).comp NNReal.continuous_coe
  have hYmono : ∀ ω, Monotone fun t => Y t ω := by
    intro ω x y hxy
    exact intervalIntegral.integral_mono_interval le_rfl x.coe_nonneg (NNReal.coe_le_coe.2 hxy)
      (ae_of_all _ fun s => hg'0 _ _) (hint ω 0 y)
  obtain ⟨τ, hτ, hiff⟩ := exists_hitting (ℱ := ℱ) hYm hYc hYmono c
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hgi] with ω hω T
  -- on this path `G` is the continuous primitive
  have hGr : ∀ t : ℝ≥0, G t ω = ENNReal.ofReal (∫ s in (0 : ℝ)..t, g s.toNNReal ω) := by
    intro t
    simp only [hG]
    rw [intervalIntegral.integral_of_le t.coe_nonneg, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 (hω t)) (ae_of_all _ fun s => hg0 _ _)]
  have hGmono : Monotone fun t => G t ω := fun x y hxy =>
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hxy))
  have hYG : ∀ t : ℝ≥0, G t ω < b → Y t ω = ∫ s in (0 : ℝ)..t, g s.toNNReal ω := by
    intro t ht
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    simp only [hg']
    rw [ite_eq_left ((hGmono (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans_lt ht)]
  have h0τ : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → (∫ s in (0 : ℝ)..t, g s.toNNReal ω) ≤ c := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hcont : ContinuousOn (fun x : ℝ => ∫ s in (0 : ℝ)..x, g s.toNNReal ω) (Set.Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (hω t) Set.left_mem_uIcc
      rwa [Set.uIcc_of_le t.coe_nonneg] at h
    set v := min (∫ s in (0 : ℝ)..t, g s.toNNReal ω) (c + 1 / 2) with hv
    have hvc : c < v := lt_min hcon (by linarith)
    set w := (c + v) / 2 with hw
    have hwmem : w ∈ Set.Icc (∫ s in (0 : ℝ)..(0 : ℝ), g s.toNNReal ω) (∫ s in (0 : ℝ)..t, g s.toNNReal ω) := by
      rw [intervalIntegral.integral_same]
      exact ⟨by linarith, le_trans (by linarith) (min_le_left _ (c + 1 / 2))⟩
    obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc t.coe_nonneg hcont hwmem
    change (∫ s in (0 : ℝ)..x, g s.toNNReal ω) = w at hxw
    set r : ℝ≥0 := x.toNNReal with hr
    have hrx : (r : ℝ) = x := Real.coe_toNNReal x hx.1
    have hGr' : G r ω < b := by
      rw [hGr, hrx, hxw, hb]
      refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_
      have := min_le_right (∫ s in (0 : ℝ)..t, g s.toNNReal ω) (c + 1 / 2)
      linarith
    have hYr : Y r ω = w := by rw [hYG r hGr', hrx, hxw]
    have h1 : τ ω ≤ r := (hiff ω r).2 (by rw [hYr]; linarith)
    have h2 : t ≤ r := WithTop.coe_le_coe.1 (ht.trans h1)
    have h3 : r = t := le_antisymm (Real.toNNReal_le_iff_le_coe.2 hx.2) h2
    have h4 : (∫ s in (0 : ℝ)..t, g s.toNNReal ω) = w := by rw [← h3, hrx, hxw]
    have h5 := min_le_left (∫ s in (0 : ℝ)..t, g s.toNNReal ω) (c + 1 / 2)
    linarith
  refine ⟨?_, fun hT => ?_⟩
  · have hA : MeasurableSet {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} := by
      have : Antitone fun s : ℝ => (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := fun x y hxy h =>
        (WithTop.coe_le_coe.2 (Real.toNNReal_mono hxy)).trans h
      exact (Set.OrdConnected.measurableSet ⟨fun x _ y hy z hz => this hz.2 hy⟩)
    rw [lintegral_indicator hA, Measure.restrict_restrict hA]
    -- the bound up to the stopping time
    set A := {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω} ∩ Set.Ioc (0 : ℝ) T with hAdef
    have hAint : ∫⁻ s in A, ENNReal.ofReal (g s.toNNReal ω) ≤ ENNReal.ofReal c := by
      refine lintegral_le_of_forall_mem _ A T _ (fun s hs => hs.2) fun u hu => ?_
      have h2 := h0τ u.toNNReal hu.1
      rw [Real.coe_toNNReal _ hu.2.1.le] at h2
      have e := hGr u.toNNReal
      simp only [hG, Real.coe_toNNReal _ hu.2.1.le] at e
      rw [e]
      exact ENNReal.ofReal_le_ofReal h2
    exact hAint
  · have hGT : G T ω < b := by
      rw [hGr, hb]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have h : ¬τ ω ≤ T := by
      rw [hiff, hYG T hGT, not_le]
      exact hT
    exact not_le.1 h

/-- Convergence in `L²` of localized integrals gives almost sure convergence along a subsequence. -/
lemma exists_subseq_tendsto (hex : QD.ItoIntegralExists.Stmt) (hiso : QD.ItoIsometry.Stmt)
    (hW : IsBrownianFamily P ℱ W) {b : κ → ℝ≥0 → Ω → ℝ} {bk : ℕ → κ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {Ik : ℕ → ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral P ℱ W b I) (hIk : ∀ k, IsItoIntegral P ℱ W (bk k) (Ik k))
    {g : ℝ≥0 → Ω → ℝ} (hg : IsStronglyProgressive ℱ g) (hg0 : ∀ s ω, 0 ≤ g s ω)
    (hgi : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => g s.toNNReal ω) volume 0 t)
    (hdom : ∀ k i s ω, (bk k i s ω - b i s ω) ^ 2 ≤ 4 * g s ω)
    (hlim : ∀ i s ω, Tendsto (fun k => bk k i s ω) atTop (𝓝 (b i s ω))) (T : ℝ≥0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun j => Ik (φ j) T ω) atTop (𝓝 (I T ω)) := by
  have : IsProbabilityMeasure P := hW.1
  have hex' := hex Ω mΩ P ℱ κ W hW ℝ
  set d : ℕ → κ → ℝ≥0 → Ω → ℝ := fun k i s ω => bk k i s ω - b i s ω with hd
  set Md : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => Ik k t ω - I t ω with hMd
  have hM : ∀ k, IsItoIntegral P ℱ W (d k) (Md k) := by
    intro k
    have h := hex'.2.2.2.1 (bk k) b (Ik k) I 1 (-1) (hIk k) hI
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  have hmeas : ∀ k, AEStronglyMeasurable (Md k T) P := by
    intro k
    exact (((hM k LinearMap.id).2.2.1 T).mono (ℱ.le T)).aestronglyMeasurable
  have htm : TendstoInMeasure P (fun k => Md k T) atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro δ hδ
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    -- the events where the dominator is small up to `T`
    set E : ℕ → Set Ω := fun R => {ω | ¬(∫ s in (0 : ℝ)..T, g s.toNNReal ω) < (R + 1 : ℝ)} with hE
    have hEm : ∀ R, NullMeasurableSet (E R) P := by
      intro R
      have hm : Measurable fun ω => ∫ s in (0 : ℝ)..T, g s.toNNReal ω := by
        let : MeasurableSpace Ω := mΩ
        have hF : Measurable fun q : Ω × ℝ => g (min q.2.toNNReal T) q.1 := by
          have hm : Measurable fun q : Ω × ℝ => ((⟨min q.2.toNNReal T, min_le_right _ _⟩ : Set.Iic T), q.1) :=
            Measurable.prodMk (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk)
              measurable_fst
          have h := ((hg T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le T)))).measurable
          exact h.comp hm
        have h := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) T))
          hF.stronglyMeasurable
        have e : (fun ω => ∫ s in (0 : ℝ)..T, g s.toNNReal ω) =
            fun ω => ∫ s in Set.Ioc (0 : ℝ) T, g (min s.toNNReal T) ω := by
          funext ω
          rw [intervalIntegral.integral_of_le T.coe_nonneg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
        rw [e]
        exact h.measurable
      exact (measurableSet_lt hm measurable_const).compl.nullMeasurableSet
    have hEt : Tendsto (fun R => P (E R)) atTop (𝓝 0) := by
      have hanti : Antitone E := by
        intro x y hxy ω hω h
        have : (x : ℝ) ≤ y := by exact_mod_cast hxy
        exact hω (h.trans_le (by linarith))
      have h := tendsto_measure_iInter_atTop (μ := P) hEm hanti ⟨0, measure_ne_top _ _⟩
      have hempty : ⋂ R, E R = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨R, hR⟩ := exists_nat_gt (∫ s in (0 : ℝ)..T, g s.toNNReal ω)
        exact (Set.mem_iInter.1 hω R) (hR.trans (by linarith))
      rwa [hempty, measure_empty] at h
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨R, hR⟩ := (hEt.eventually (gt_mem_nhds hη2)).exists
    have hc : (0 : ℝ) < R + 1 := by positivity
    obtain ⟨τ, hτ, hloc⟩ := exists_localizing (P := P) hg hg0 hgi hc
    choose J hJ hJs using fun k => hex'.2.2.2.2 (d k) (Md k) τ hτ (hM k)
    set e : ℕ → κ → ℝ≥0 → Ω → ℝ := fun k i t ω => {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (d k i t) ω with he
    set Φ : ℕ → Ω → ℝ≥0∞ := fun k ω => ∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (e k i s.toNNReal ω ^ 2)
      with hΦ
    have heprog : ∀ k i, IsStronglyProgressive ℱ (e k i) := fun k i => (hJ k LinearMap.id).1 i
    -- the pointwise domination
    set D : Ω → ℝ → ℝ≥0∞ := fun ω s => (Fintype.card κ * 4 : ℝ≥0∞) *
      {s : ℝ | (s.toNNReal : WithTop ℝ≥0) ≤ τ ω}.indicator (fun s => ENNReal.ofReal (g s.toNNReal ω)) s with hD
    have hbound : ∀ k ω (s : ℝ), ∑ i, ENNReal.ofReal (e k i s.toNNReal ω ^ 2) ≤ D ω s := by
      intro k ω s
      by_cases hs : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω
      · have h1 : ∀ i, ENNReal.ofReal (e k i s.toNNReal ω ^ 2) ≤ 4 * ENNReal.ofReal (g s.toNNReal ω) := by
          intro i
          have : e k i s.toNNReal ω = d k i s.toNNReal ω := Set.indicator_of_mem (by exact hs) _
          rw [this, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hdom _ _ _ _)
        refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
        simp only [hD]
        rw [Set.indicator_of_mem (by exact hs), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      · have h1 : ∀ i, e k i s.toNNReal ω = 0 := fun i => Set.indicator_of_notMem (by exact hs) _
        simp [h1]
    have hDfin : ∀ᵐ ω ∂P, (∫⁻ s in Set.Ioc (0 : ℝ) T, D ω s) ≤
        (Fintype.card κ * 4 : ℝ≥0∞) * ENNReal.ofReal (R + 1) := by
      filter_upwards [hloc] with ω hω
      simp only [hD]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top)]
      exact mul_le_mul_right (hω T).1 _
    have hfin : (Fintype.card κ * 4 : ℝ≥0∞) * ENNReal.ofReal (R + 1) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
    have hΦle : ∀ k, ∀ᵐ ω ∂P, Φ k ω ≤ (Fintype.card κ * 4 : ℝ≥0∞) * ENNReal.ofReal (R + 1) := by
      intro k
      filter_upwards [hDfin] with ω hω
      exact (lintegral_mono fun s => hbound k ω s).trans hω
    have hme : ∀ k ω, Measurable fun s : ℝ => ∑ i, ENNReal.ofReal (e k i s.toNNReal ω ^ 2) := by
      intro k ω
      refine Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp ?_
      exact ((measurable_path (heprog k i) ω).measurable.comp measurable_real_toNNReal).pow_const 2
    have hΦm : ∀ k, Measurable (Φ k) := by
      intro k
      have hF : Measurable fun q : Ω × ℝ => ∑ i, ENNReal.ofReal (e k i (min q.2.toNNReal T) q.1 ^ 2) := by
        refine Finset.measurable_sum _ fun i _ => ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ 2)
        have hm : Measurable fun q : Ω × ℝ => ((⟨min q.2.toNNReal T, min_le_right _ _⟩ : Set.Iic T), q.1) :=
          Measurable.prodMk (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk)
            measurable_fst
        have h := ((heprog k i T).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le T)))).measurable
        exact h.comp hm
      have h := Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) T)) hF
      have e' : Φ k = fun ω => ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ∑ i, ENNReal.ofReal (e k i (min s.toNNReal T) ω ^ 2) := by
        funext ω
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
      rw [e']
      exact h
    have hΦ0 : Tendsto (fun k => ∫⁻ ω, Φ k ω ∂P) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := P) (F := Φ) (f := fun _ => 0)
        (fun _ => (Fintype.card κ * 4 : ℝ≥0∞) * ENNReal.ofReal (R + 1)) hΦm hΦle
        (by rw [lintegral_const, measure_univ, mul_one]; exact hfin) ?_
      · simpa using h
      filter_upwards [hDfin] with ω hω
      have h := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
        (F := fun k s => ∑ i, ENNReal.ofReal (e k i s.toNNReal ω ^ 2)) (f := fun _ => 0) (D ω)
        (fun k => hme k ω) (fun k => ae_of_all _ fun s => hbound k ω s) (ne_top_of_le_ne_top hfin hω) ?_
      · simpa [hΦ] using h
      refine ae_of_all _ fun s => ?_
      have h0 : ∀ i, Tendsto (fun k => ENNReal.ofReal (e k i s.toNNReal ω ^ 2)) atTop (𝓝 0) := by
        intro i
        have h1 : Tendsto (fun k => e k i s.toNNReal ω) atTop (𝓝 0) := by
          by_cases hs : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω
          · have : ∀ k, e k i s.toNNReal ω = bk k i s.toNNReal ω - b i s.toNNReal ω :=
              fun k => Set.indicator_of_mem (by exact hs) _
            simp only [this]
            simpa using (hlim i s.toNNReal ω).sub_const (b i s.toNNReal ω)
          · have : ∀ k, e k i s.toNNReal ω = 0 := fun k => Set.indicator_of_notMem (by exact hs) _
            simp only [this]
            exact tendsto_const_nhds
        simpa using ENNReal.tendsto_ofReal (h1.pow 2)
      simpa using tendsto_finsetSum Finset.univ fun i _ => h0 i
    have hL2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (J k T ω ^ 2) ∂P = ∫⁻ ω, Φ k ω ∂P := by
      intro k
      have hfinite : ∫⁻ ω, Φ k ω ∂P < ⊤ := by
        refine lt_of_le_of_lt (lintegral_mono_ae (hΦle k)) ?_
        rw [lintegral_const, measure_univ, mul_one]
        exact hfin.lt_top
      have h := hiso Ω mΩ P ℱ κ W hW (e k) (J k T |> fun _ => J k) (hJ k LinearMap.id) T hfinite
      exact h.2.2.1
    have hδ2 : ENNReal.ofReal (δ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have hJt : Tendsto (fun k => (∫⁻ ω, Φ k ω ∂P) / ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.div_const hΦ0 (Or.inr hδ2)
      rwa [ENNReal.zero_div] at h
    filter_upwards [hJt.eventually (gt_mem_nhds hη2)] with k hk
    have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | δ ≤ ‖Md k T ω - 0‖} →
        ω ∈ E R ∪ {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (J k T ω ^ 2)} := by
      filter_upwards [hloc, hJs k] with ω hω hs hmem
      by_cases hER : ω ∈ E R
      · exact Or.inl hER
      refine Or.inr ?_
      simp only [hE, Set.mem_ofPred_eq, not_not] at hER
      have hlt := (hω T).2 hER
      have e1 : J k T ω = Md k T ω := by
        rw [hs T, stoppedProcess_eq_of_le hlt.le]
      change δ ≤ ‖Md k T ω - 0‖ at hmem
      rw [sub_zero, Real.norm_eq_abs] at hmem
      change ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (J k T ω ^ 2)
      rw [e1, ← sq_abs (Md k T ω)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hmem 2)
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    have hJm : AEMeasurable (fun ω => ENNReal.ofReal (J k T ω ^ 2)) P := by
      have h := (((hJ k LinearMap.id).2.2.1 T).mono (ℱ.le T)).measurable
      exact (ENNReal.measurable_ofReal.comp (h.pow_const 2)).aemeasurable
    have hmarkov := meas_ge_le_lintegral_div (μ := P) hJm hδ2 ENNReal.ofReal_ne_top
    rw [hL2] at hmarkov
    exact (add_le_add hR.le (hmarkov.trans hk.le)).trans_eq (ENNReal.add_halves η)
  obtain ⟨φ, hφ, h⟩ := htm.exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h] with ω hω
  have h2 := hω.add_const (I T ω)
  simpa only [hMd, sub_add_cancel, zero_add] using h2

end QD.M2Schatten
