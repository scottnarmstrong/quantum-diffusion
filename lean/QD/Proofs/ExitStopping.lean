module

public import QD.Statements.Exist.ExitStopping
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Sequences

/-!
# Claim `ExitStopping` (exit times are stopping times): the proof

The exit time is the infimum of the failure times in `[s_in, s_fin]` together with `s_fin`; read in `ℝ≥0` (`exitTime_toNNReal`).

(1) Open failure set, right-continuous paths: `{τ < t}` is the union over the times `q < t` of a countable dense set of
`{X_q ∈ O}`, so it lies in `ℱ t`, and `τ` is a stopping time of the right-continuous filtration.

(2) Closed failure set: near a time without failure the path stays a fixed distance away from `F` (right-continuity, left-continuity
off `T`, the left limit at `T`; `exists_thickening_eventually`). Hence the set of failure times is closed, the infimum is attained,
and `{τ ≤ i}` is described by the left limits at the times of `T`, the value at `i`, and the countable condition that `X_q` comes
arbitrarily close to `F` at times `q ≤ i` of a dense set (compactness of `[s_in, i]`).
-/

public section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal

namespace QD.ExitStopping

/-- The exit time with a predicate read through `Real.toNNReal`, as an infimum in `ℝ≥0`. -/
lemma exitTime_toNNReal (sIn sFin : ℝ≥0) (P : ℝ≥0 → Prop) :
    (M4.exitTime sIn sFin (fun t : ℝ => P t.toNNReal)).toNNReal =
      sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ P t} ∪ {sFin}) := by
  have hset : ({t : ℝ | (sIn : ℝ) ≤ t ∧ t ≤ sFin ∧ ¬ P t.toNNReal} ∪ {(sFin : ℝ)}) =
      ((↑) : ℝ≥0 → ℝ) '' ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ P t} ∪ {sFin}) := by
    ext t
    constructor
    · rintro (⟨h1, h2, h3⟩ | h)
      · have ht : 0 ≤ t := sIn.2.trans h1
        refine ⟨t.toNNReal, Or.inl ⟨?_, Real.toNNReal_le_iff_le_coe.2 h2, h3⟩, Real.coe_toNNReal t ht⟩
        exact (Real.le_toNNReal_iff_coe_le ht).2 h1
      · exact ⟨sFin, Or.inr rfl, (mem_singleton_iff.1 h).symm⟩
    · rintro ⟨u, (⟨h1, h2, h3⟩ | h), rfl⟩
      · exact Or.inl ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2, by simpa using h3⟩
      · rw [mem_singleton_iff.1 h]
        exact Or.inr rfl
  rw [M4.exitTime, hset, ← NNReal.coe_sInf, Real.toNNReal_coe]

/-- A point outside a closed set has a neighbourhood that avoids every small thickening of it. -/
lemma exists_thickening_eventually {E : Type*} [PseudoMetricSpace E] {F : Set E} (hF : IsClosed F) {y : E}
    (hy : y ∉ F) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 y, x ∉ thickening δ F := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl y hy
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with δ hδ
  filter_upwards [ball_mem_nhds y (half_pos hr)] with x hx
  intro hmem
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hmem
  have hzy : z ∈ ball y r := by
    rw [mem_ball] at hx ⊢
    have := dist_triangle z x y
    rw [dist_comm] at hxz
    linarith [hδ.2]
  exact hball hzy hz

/-- Near a time of `[s_in, s_fin]` without failure, the path stays a fixed distance away from `F`, and no other time of `T`
occurs. -/
lemma local_good {E : Type*} [PseudoMetricSpace E] {x xl : ℝ≥0 → E} {sIn sFin : ℝ≥0} {F : Set E} {T : Finset ℝ≥0}
    (hF : IsClosed F) (hR : ∀ t, sIn ≤ t → t < sFin → ContinuousWithinAt x (Ici t) t)
    (hL : ∀ t, sIn < t → t ≤ sFin → t ∉ T → ContinuousWithinAt x (Iic t) t)
    (hT : ∀ t, t ∈ T → sIn < t → t ≤ sFin → Tendsto x (𝓝[<] t) (𝓝 (xl t)))
    {t : ℝ≥0} (ht : t ∈ Icc sIn sFin) (hg : x t ∉ F ∧ (t ∈ T → sIn < t → xl t ∉ F)) :
    ∃ δ > 0, ∀ᶠ u in 𝓝[Icc sIn sFin] t, x u ∉ thickening δ F ∧ (u ∈ T → u = t) := by
  have hA1 := exists_thickening_eventually hF hg.1
  have hright : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝[Icc sIn sFin ∩ Ici t] t, x u ∉ thickening δ F := by
    rcases ht.2.lt_or_eq with htF | htF
    · filter_upwards [hA1] with δ hδ
      exact ((hR t ht.1 htF).tendsto.eventually hδ).filter_mono (nhdsWithin_mono _ inter_subset_right)
    · filter_upwards [hA1] with δ hδ
      refine eventually_nhdsWithin_of_forall fun u hu => ?_
      rw [le_antisymm (hu.1.2.trans htF.ge) hu.2]
      exact hδ.self_of_nhds
  have hleft : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝[Icc sIn sFin ∩ Iio t] t, x u ∉ thickening δ F := by
    rcases ht.1.lt_or_eq with hst | hst
    · by_cases hTt : t ∈ T
      · filter_upwards [exists_thickening_eventually hF (hg.2 hTt hst)] with δ hδ
        exact ((hT t hTt hst ht.2).eventually hδ).filter_mono (nhdsWithin_mono _ inter_subset_right)
      · filter_upwards [hA1] with δ hδ
        exact ((hL t hst ht.2 hTt).tendsto.eventually hδ).filter_mono
          (nhdsWithin_mono _ (inter_subset_right.trans Iio_subset_Iic_self))
    · subst hst
      exact Eventually.of_forall fun δ => eventually_nhdsWithin_of_forall fun u hu =>
        absurd hu.2 (not_lt.2 hu.1.1)
  obtain ⟨δ, ⟨hr, hl⟩, hδ⟩ := ((hright.and hleft).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  have hsplit : Icc sIn sFin = (Icc sIn sFin ∩ Ici t) ∪ (Icc sIn sFin ∩ Iio t) := by
    rw [← inter_union_distrib_left, Ici_union_Iio, inter_univ]
  have hTev : ∀ᶠ u in 𝓝[Icc sIn sFin] t, u ∈ T → u = t := by
    have hmem : ((T.erase t : Finset ℝ≥0) : Set ℝ≥0)ᶜ ∈ 𝓝 t :=
      (T.erase t).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hmem] with u hu huT
    by_contra hne
    exact hu (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, huT⟩))
  refine Eventually.and ?_ hTev
  rw [hsplit, nhdsWithin_union]
  exact eventually_sup.2 ⟨hr, hl⟩

/-- Part (1): an open failure set and right-continuous paths give a stopping time of `ℱ.rightCont`. -/
theorem part_one (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (E : Type) [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (X : ℝ≥0 → Ω → E) (sIn sFin : ℝ≥0) (hX : ∀ t, Measurable[ℱ t] (X t))
    (hR : ∀ ω (t : ℝ≥0), sIn ≤ t → t < sFin → ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t)
    (O : Set E) (hO : IsOpen O) :
    IsStoppingTime ℱ.rightCont
      (fun ω => ((M4.exitTime sIn sFin (fun t : ℝ => X t.toNNReal ω ∉ O)).toNNReal : WithTop ℝ≥0)) := by
  have heq : ∀ ω, (M4.exitTime sIn sFin (fun t : ℝ => X t.toNNReal ω ∉ O)).toNNReal =
      sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ X t ω ∉ O} ∪ {sFin}) :=
    fun ω => exitTime_toNNReal sIn sFin (fun t => X t ω ∉ O)
  simp only [heq]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i => ℱ.le_rightCont i _ ?_
  have hset : {ω | ((sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ X t ω ∉ O} ∪ {sFin}) : ℝ≥0) : WithTop ℝ≥0) < i} =
      {ω | sFin < i} ∪ ⋃ q ∈ {q | q ∈ D ∧ sIn ≤ q ∧ q < i ∧ q ≤ sFin}, {ω | X q ω ∈ O} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_lt_coe, mem_union, mem_iUnion, exists_prop]
    rw [csInf_lt_iff (OrderBot.bddBelow _) ⟨sFin, Or.inr rfl⟩]
    constructor
    · rintro ⟨b, hb | hb, hbi⟩
      · obtain ⟨h1, -, h3⟩ := hb
        rw [not_not] at h3
        by_cases hFi : sFin < i
        · exact Or.inl hFi
        right
        push Not at hFi
        have hev : ∀ᶠ u in 𝓝[≥] b, X u ω ∈ O :=
          (hR ω b h1 (hbi.trans_le hFi)).eventually_mem (hO.mem_nhds h3)
        obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
        obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hu hbi)
        have hqi : q < i := hq.2.trans_le (min_le_right _ _)
        exact ⟨q, ⟨hqD, h1.trans hq.1.le, hqi, hqi.le.trans hFi⟩, hsub ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
      · left
        rwa [mem_singleton_iff.1 hb] at hbi
    · rintro (h | ⟨q, ⟨-, h1, h2, h3⟩, hq⟩)
      · exact ⟨sFin, Or.inr rfl, h⟩
      · exact ⟨q, Or.inl ⟨h1, h3, not_not.2 hq⟩, h2⟩
  rw [hset]
  refine (MeasurableSet.const _).union (MeasurableSet.biUnion (hDc.mono fun q hq => hq.1) fun q hq => ?_)
  exact ℱ.mono hq.2.2.1.le _ (hX q hO.measurableSet)

/-- Part (2): a closed failure set, finitely many deterministic changes, both sides tested there, give a stopping time of `ℱ`. -/
theorem part_two (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (E : Type) [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (X : ℝ≥0 → Ω → E) (sIn sFin : ℝ≥0) (hX : ∀ t, Measurable[ℱ t] (X t))
    (hR : ∀ ω (t : ℝ≥0), sIn ≤ t → t < sFin → ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t)
    (F : Set E) (T : Finset ℝ≥0) (XL : ℝ≥0 → Ω → E) (hF : IsClosed F) (hXL : ∀ t, Measurable[ℱ t] (XL t))
    (hLc : ∀ ω (t : ℝ≥0), sIn < t → t ≤ sFin → t ∉ T → ContinuousWithinAt (fun u => X u ω) (Set.Iic t) t)
    (hT : ∀ ω (t : ℝ≥0), t ∈ T → sIn < t → t ≤ sFin → Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 (XL t ω))) :
    IsStoppingTime ℱ
      (fun ω => ((M4.exitTime sIn sFin (fun t : ℝ =>
        X t.toNNReal ω ∉ F ∧ (t.toNNReal ∈ T → sIn < t.toNNReal → XL t.toNNReal ω ∉ F))).toNNReal : WithTop ℝ≥0)) := by
  have heq : ∀ ω, (M4.exitTime sIn sFin (fun t : ℝ =>
      X t.toNNReal ω ∉ F ∧ (t.toNNReal ∈ T → sIn < t.toNNReal → XL t.toNNReal ω ∉ F))).toNNReal =
      sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ (X t ω ∉ F ∧ (t ∈ T → sIn < t → XL t ω ∉ F))} ∪ {sFin}) :=
    fun ω => exitTime_toNNReal sIn sFin (fun t => X t ω ∉ F ∧ (t ∈ T → sIn < t → XL t ω ∉ F))
  simp only [heq]
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  intro i
  have hset : {ω | ((sInf ({t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ (X t ω ∉ F ∧ (t ∈ T → sIn < t → XL t ω ∉ F))} ∪ {sFin}) :
      ℝ≥0) : WithTop ℝ≥0) ≤ i} =
      {ω | sFin ≤ i} ∪ (⋃ s ∈ {s | s ∈ T ∧ sIn < s ∧ s ≤ i}, {ω | XL s ω ∈ F}) ∪ {ω | sIn ≤ i ∧ X i ω ∈ F} ∪
        ⋂ n : ℕ, ⋃ q ∈ {q | q ∈ D ∧ sIn ≤ q ∧ q ≤ i}, {ω | X q ω ∈ thickening (1 / ((n : ℝ) + 1)) F} := by
    ext ω
    set S : Set ℝ≥0 := {t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ (X t ω ∉ F ∧ (t ∈ T → sIn < t → XL t ω ∉ F))} ∪ {sFin} with hS
    have hne : S.Nonempty := ⟨sFin, Or.inr rfl⟩
    have hbdd : BddBelow S := OrderBot.bddBelow S
    have hA : IsClosed {t | sIn ≤ t ∧ t ≤ sFin ∧ ¬ (X t ω ∉ F ∧ (t ∈ T → sIn < t → XL t ω ∉ F))} := by
      rw [isClosed_iff_frequently]
      intro t hfreq
      have htI : t ∈ Icc sIn sFin := isClosed_iff_frequently.1 isClosed_Icc t (hfreq.mono fun y hy => ⟨hy.1, hy.2.1⟩)
      refine ⟨htI.1, htI.2, fun hg => ?_⟩
      obtain ⟨δ, hδ, hev⟩ := local_good hF (hR ω) (hLc ω) (hT ω) htI hg
      have hfreq' : Filter.Frequently (fun y => sIn ≤ y ∧ y ≤ sFin ∧ ¬ (X y ω ∉ F ∧ (y ∈ T → sIn < y → XL y ω ∉ F)))
          (𝓝[Icc sIn sFin] t) :=
        frequently_nhdsWithin_iff.2 (hfreq.mono fun y hy => ⟨hy, hy.1, hy.2.1⟩)
      obtain ⟨y, ⟨-, -, hy⟩, hyδ, hyT⟩ := (hfreq'.and_eventually hev).exists
      refine hy ⟨fun hyF => hyδ (self_subset_thickening hδ F hyF), fun hyT' => ?_⟩
      obtain rfl := hyT hyT'
      exact hg.2 hyT'
    have hclosed : IsClosed S := hA.union isClosed_singleton
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_iUnion, mem_iInter, exists_prop]
    constructor
    · intro hτ
      by_cases hFi : sFin ≤ i
      · exact Or.inl (Or.inl (Or.inl hFi))
      push Not at hFi
      rcases hclosed.csInf_mem hne hbdd with ⟨h1, -, h3⟩ | h
      · simp only [not_and_or, not_not, not_imp] at h3
        rcases h3 with h3 | ⟨hT', hs, hXL'⟩
        · rcases hτ.lt_or_eq with hlt | heq'
          · right
            intro n
            have hev : ∀ᶠ u in 𝓝[≥] sInf S, X u ω ∈ thickening (1 / ((n : ℝ) + 1)) F :=
              (hR ω _ h1 (hlt.trans hFi)).eventually_mem
                (isOpen_thickening.mem_nhds (self_subset_thickening (by positivity) F h3))
            obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
            obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hu hlt)
            exact ⟨q, ⟨hqD, h1.trans hq.1.le, (hq.2.trans_le (min_le_right _ _)).le⟩,
              hsub ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
          · left; right
            rw [← heq']
            exact ⟨h1, h3⟩
        · exact Or.inl (Or.inl (Or.inr ⟨sInf S, ⟨hT', hs, hτ⟩, hXL'⟩))
      · exact absurd (mem_singleton_iff.1 h ▸ hτ) (not_le.2 hFi)
    · intro h
      by_cases hFi : sFin ≤ i
      · exact (csInf_le hbdd (Or.inr rfl)).trans hFi
      push Not at hFi
      rcases h with ((h | ⟨s, ⟨hsT, hs1, hs2⟩, hs⟩) | ⟨h1, h2⟩) | h
      · exact absurd h (not_le.2 hFi)
      · exact (csInf_le hbdd (Or.inl ⟨hs1.le, hs2.trans hFi.le, fun hg => hg.2 hsT hs1 hs⟩)).trans hs2
      · exact csInf_le hbdd (Or.inl ⟨h1, hFi.le, fun hg => hg.1 h2⟩)
      · choose q hq hqX using h
        obtain ⟨s, hs, φ, hφ, hlim⟩ :=
          (isCompact_Icc : IsCompact (Icc sIn i)).tendsto_subseq (x := q) fun n => ⟨(hq n).2.1, (hq n).2.2⟩
        by_contra hcon
        have hsF : s ∈ Icc sIn sFin := ⟨hs.1, hs.2.trans hFi.le⟩
        have hgood : X s ω ∉ F ∧ (s ∈ T → sIn < s → XL s ω ∉ F) := by
          by_contra hb
          exact hcon ((csInf_le hbdd (Or.inl ⟨hsF.1, hsF.2, hb⟩)).trans hs.2)
        obtain ⟨δ, hδ, hev⟩ := local_good hF (hR ω) (hLc ω) (hT ω) hsF hgood
        have hlim' : Tendsto (q ∘ φ) atTop (𝓝[Icc sIn sFin] s) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
            ⟨(hq (φ n)).2.1, (hq (φ n)).2.2.trans hFi.le⟩⟩
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        obtain ⟨n, hn1, hn2⟩ := ((hlim'.eventually hev).and (eventually_ge_atTop N)).exists
        refine hn1.1 (thickening_mono ?_ F (hqX (φ n)))
        exact ((Nat.one_div_le_one_div (hn2.trans (hφ.id_le n))).trans hN.le)
  rw [hset]
  refine (((MeasurableSet.const _).union ?_).union ?_).union ?_
  · exact MeasurableSet.biUnion ((T.finite_toSet.subset fun s hs => hs.1).countable) fun s hs =>
      ℱ.mono hs.2.2 _ (hXL s hF.measurableSet)
  · exact (MeasurableSet.const _).inter (hX i hF.measurableSet)
  · exact MeasurableSet.iInter fun n => MeasurableSet.biUnion (hDc.mono fun q hq => hq.1) fun q hq =>
      ℱ.mono hq.2.2 _ (hX q isOpen_thickening.measurableSet)

end QD.ExitStopping

/-- **Claim `ExitStopping`**: exit times are stopping times. -/
theorem QD.ExitStopping.proof : QD.ExitStopping.Stmt := by
  intro Ω mΩ ℱ E _ _ _ X sIn sFin _ hX hR
  exact ⟨QD.ExitStopping.part_one Ω mΩ ℱ E X sIn sFin hX hR,
    fun F T XL hF hXL hLc hT => QD.ExitStopping.part_two Ω mΩ ℱ E X sIn sFin hX hR F T XL hF hXL hLc hT⟩
