module

public import QD.Proofs.ItoFormula.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Hitting times of closed levels by almost surely continuous processes

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

Let `V` be a real process, measurable at each time `u ≥ a` for `ℱ u` and with almost surely continuous paths on `[a, ∞)`.
The first time `ρ ≥ a` with `V ρ ≥ L` is a stopping time of the null-completed filtration `QD.ItoFormula.nullFiltration ℱ P`
once it is set to `⊤` on a measurable null set containing the discontinuous paths
(`QD.ItoFormula.exists_hittingTime`): on a continuous path, `ρ ≤ u` if and only if `V > L - 1/(k+1)` at some time of the
countable set `{a, u} ∪ (ℚ ∩ (a, u))` for every `k`. `ℱ` need not be right-continuous.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace QD.ItoFormula

/-- The countable set `{a, u} ∪ (ℚ ∩ (a, u))` of times. -/
def ratTimes (a u : ℝ≥0) : Set ℝ≥0 :=
  {a, u} ∪ (fun q : ℚ => Real.toNNReal q) '' {q : ℚ | (a : ℝ) < q ∧ (q : ℝ) < u}

lemma ratTimes_countable (a u : ℝ≥0) : (ratTimes a u).Countable :=
  ((countable_singleton u).insert a).union ((Set.to_countable _).image _)

lemma ratTimes_subset {a u : ℝ≥0} (hau : a ≤ u) : ratTimes a u ⊆ Icc a u := by
  rintro v (hv | ⟨q, ⟨hq1, hq2⟩, rfl⟩)
  · rcases hv with rfl | rfl
    · exact ⟨le_rfl, hau⟩
    · exact ⟨hau, le_rfl⟩
  · have hq0 : (0 : ℝ) ≤ q := le_trans a.2 hq1.le
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq2.le

lemma Icc_subset_closure_ratTimes {a u : ℝ≥0} : Icc a u ⊆ closure (ratTimes a u) := by
  intro v ⟨hav, hvu⟩
  rcases hav.eq_or_lt with rfl | hav'
  · exact subset_closure (Or.inl (Or.inl rfl))
  rcases hvu.eq_or_lt with rfl | hvu'
  · exact subset_closure (Or.inl (Or.inr rfl))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h1 : max (a : ℝ) ((v : ℝ) - ε) < min (u : ℝ) ((v : ℝ) + ε) := by
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
    · exact_mod_cast hav'.trans hvu'
    · have : (a : ℝ) < v := hav'; linarith
    · have : (v : ℝ) < u := hvu'; linarith
    · linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
  have hqa : (a : ℝ) < q := (le_max_left _ _).trans_lt hq1
  have hq0 : (0 : ℝ) ≤ q := a.2.trans hqa.le
  refine ⟨Real.toNNReal q, Or.inr ⟨q, ⟨hqa, hq2.trans_le (min_le_left _ _)⟩, rfl⟩, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_lt]
  constructor
  · have := hq2.trans_le (min_le_right _ _); linarith
  · have := (le_max_right _ _).trans_lt hq1; linarith

/-- On a path continuous on `[a, u]`, the level `L` is reached in `[a, u]` if and only if `V > L - 1/(k+1)` at some time of
`ratTimes a u`, for every `k`. -/
lemma exists_le_iff_ratTimes {g : ℝ≥0 → ℝ} {a u : ℝ≥0} (hau : a ≤ u) (hg : ContinuousOn g (Icc a u)) (L : ℝ) :
    (∃ v, a ≤ v ∧ v ≤ u ∧ L ≤ g v) ↔ ∀ k : ℕ, ∃ q ∈ ratTimes a u, L - 1 / ((k : ℝ) + 1) < g q := by
  constructor
  · rintro ⟨v, hav, hvu, hLv⟩ k
    have hk : L - 1 / ((k : ℝ) + 1) < g v := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hcl := Icc_subset_closure_ratTimes ⟨hav, hvu⟩
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl
    have hev : ∀ᶠ w in 𝓝[ratTimes a u] v, L - 1 / ((k : ℝ) + 1) < g w :=
      ((hg v ⟨hav, hvu⟩).mono (ratTimes_subset hau)).eventually (lt_mem_nhds hk)
    obtain ⟨w, hw1, hw2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨w, hw2, hw1⟩
  · intro h
    obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hau) hg
    refine ⟨v, hv.1, hv.2, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq, hlt⟩ := h k
    have := hmax (ratTimes_subset hau hq)
    simp only [mem_ofPred_eq] at this
    linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Hitting times.** The first time `≥ a` at which an almost surely continuous process reaches the level `L` is, after a
modification on a null set, a stopping time of the null-completed filtration. -/
theorem exists_hittingTime (V : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (hV : ∀ u, a ≤ u → Measurable[ℱ u] (V u))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => V u ω) (Ici a)) (L : ℝ) :
    ∃ ρ : Ω → WithTop ℝ≥0, IsStoppingTime (nullFiltration ℱ P) ρ ∧ (∀ ω, (a : WithTop ℝ≥0) ≤ ρ ω) ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ρ ω ≤ u ↔ ∃ v, a ≤ v ∧ v ≤ u ∧ L ≤ V v ω := by
  classical
  set C := toMeasurable P {ω | ¬ ContinuousOn (fun u => V u ω) (Ici a)} with hC_def
  have hCm : MeasurableSet C := measurableSet_toMeasurable _ _
  have hC0 : P C = 0 := by
    rw [hC_def, measure_toMeasurable]
    exact ae_iff.1 hc
  have hCc {ω : Ω} (hω : ω ∉ C) : ContinuousOn (fun u => V u ω) (Ici a) := by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let S (ω : Ω) : Set ℝ≥0 := {v | a ≤ v ∧ L ≤ V v ω}
  let ρ (ω : Ω) : WithTop ℝ≥0 := if ω ∉ C ∧ (S ω).Nonempty then ((sInf (S ω) : ℝ≥0) : WithTop ℝ≥0) else ⊤
  -- on a continuous path, the infimum is attained
  have hmem {ω : Ω} (hω : ω ∉ C) (hne : (S ω).Nonempty) : sInf (S ω) ∈ S ω := by
    have hcl : IsClosed (S ω) := by
      have := (hCc hω).preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := L))
      exact this
    exact hcl.csInf_mem hne (OrderBot.bddBelow _)
  have hiff {ω : Ω} (hω : ω ∉ C) (u : ℝ≥0) : ρ ω ≤ u ↔ ∃ v, a ≤ v ∧ v ≤ u ∧ L ≤ V v ω := by
    by_cases hne : (S ω).Nonempty
    · rw [show ρ ω = ((sInf (S ω) : ℝ≥0) : WithTop ℝ≥0) from ite_eq_left ⟨hω, hne⟩, WithTop.coe_le_coe]
      constructor
      · intro h
        exact ⟨sInf (S ω), (hmem hω hne).1, h, (hmem hω hne).2⟩
      · rintro ⟨v, hav, hvu, hL⟩
        exact (csInf_le (OrderBot.bddBelow _) (show v ∈ S ω from ⟨hav, hL⟩)).trans hvu
    · rw [show ρ ω = ⊤ from ite_eq_right fun h => hne h.2]
      simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
      rintro ⟨v, hav, -, hL⟩
      exact hne ⟨v, hav, hL⟩
  refine ⟨ρ, fun u => ?_, fun ω => ?_, ?_⟩
  · -- the stopping time property
    let D : Set Ω := if a ≤ u then ⋂ k : ℕ, ⋃ q ∈ ratTimes a u, {ω | L - 1 / ((k : ℝ) + 1) < V q ω} else ∅
    have hD : MeasurableSet[ℱ u] D := by
      by_cases hau : a ≤ u
      · simp only [D, hau, ite_true]
        refine MeasurableSet.iInter fun k => MeasurableSet.biUnion (ratTimes_countable a u) fun q hq => ?_
        have hq' := ratTimes_subset hau hq
        exact ℱ.mono hq'.2 _ (hV q hq'.1 measurableSet_Ioi)
      · simp only [D, hau, ite_false]
        exact @MeasurableSet.empty _ (ℱ u)
    have heq : {ω | ρ ω ≤ u} = Cᶜ ∩ D := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
      by_cases hω : ω ∈ C
      · rw [show ρ ω = ⊤ from ite_eq_right fun h => h.1 hω]
        simp only [hω, top_le_iff, WithTop.coe_ne_top, not_true_eq_false, false_and]
      · simp only [hω, not_false_eq_true, true_and, hiff hω u]
        by_cases hau : a ≤ u
        · simp only [D, hau, ite_true, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
          exact exists_le_iff_ratTimes hau ((hCc hω).mono Icc_subset_Ici_self) L
        · simp only [D, hau, ite_false, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro v hav hvu _
          exact hau (hav.trans hvu)
    rw [heq]
    exact (measurableSet_nullFiltration_of_null hCm hC0 u).compl.inter (le_nullFiltration u _ hD)
  · by_cases h : ω ∉ C ∧ (S ω).Nonempty
    · rw [show ρ ω = ((sInf (S ω) : ℝ≥0) : WithTop ℝ≥0) from ite_eq_left h]
      exact WithTop.coe_le_coe.2 (le_csInf h.2 fun v hv => hv.1)
    · rw [show ρ ω = ⊤ from ite_eq_right h]
      exact le_top
  · have : ∀ᵐ ω ∂P, ω ∉ C := measure_eq_zero_iff_ae_notMem.1 hC0
    filter_upwards [this] with ω hω u using hiff hω u

/-- On a path continuous on `[a, ∞)` and at most `L` at time `a`, a process stays at most `L` up to and including its
hitting time of `[L, ∞)`. -/
lemma le_of_le_hittingTime {g : ℝ≥0 → ℝ} {a : ℝ≥0} (hg : ContinuousOn g (Ici a)) {L : ℝ} (ha : g a ≤ L)
    {ρ : WithTop ℝ≥0} (hρ : ∀ u : ℝ≥0, ρ ≤ u ↔ ∃ v, a ≤ v ∧ v ≤ u ∧ L ≤ g v) {u : ℝ≥0} (hau : a ≤ u)
    (huρ : (u : WithTop ℝ≥0) ≤ ρ) : g u ≤ L := by
  have hlt : ∀ w : ℝ≥0, a ≤ w → w < u → g w < L := by
    intro w haw hwu
    by_contra hw
    have := (hρ w).2 ⟨w, haw, le_rfl, not_lt.1 hw⟩
    exact absurd (huρ.trans this) (not_le.2 (WithTop.coe_lt_coe.2 hwu))
  rcases hau.eq_or_lt with rfl | hau'
  · exact ha
  have hcl : IsClosed (Icc a u ∩ g ⁻¹' Iic L) :=
    (hg.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico a u ⊆ Icc a u ∩ g ⁻¹' Iic L := fun w hw => ⟨Ico_subset_Icc_self hw, (hlt w hw.1 hw.2).le⟩
  have := hcl.closure_subset_iff.2 hsub (by rw [closure_Ico hau'.ne]; exact ⟨hau, le_rfl⟩)
  exact this.2

end QD.ItoFormula
