module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The exit time from a closed set after a deterministic time (proof of Lemma 13.9)

On a continuous stretch `[c, T]` between two corrections the comparison path is adapted only from `c` on (its value at `c`
contains the correction chosen at `c`). `exists_exit_from`: for a process `X` adapted at the times `≥ c` and a closed set `F`,
the infimum of `T` and of the times `r ∈ [c, T]` of a countable dense set with `X r ∉ F` is an `ℱ₊`-stopping time `σ ∈ [c, T]`;
it is not before any `s ≤ T` up to which `X` stays in `F` from `c` on, and a path continuous on `[c, T]` that starts in `F` at `c`
stays in `F` on `[c, σ]`. No regularity of the paths is needed for the stopping property ("the predictable stopped integrands",
proof of Lemma 13.9; the null set of discontinuous paths costs nothing).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Tail

theorem exists_exit_from {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) {c T : ℝ≥0} (hcT : c ≤ T)
    (hX : ∀ t, c ≤ t → Measurable[ℱ t] (X t)) (F : Set E) (hF : IsClosed F) :
    ∃ σ : Ω → ℝ≥0, IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (∀ ω, c ≤ σ ω ∧ σ ω ≤ T) ∧
      (∀ ω s, s ≤ T → (∀ u, c ≤ u → u ≤ s → X u ω ∈ F) → s ≤ σ ω) ∧
      ∀ ω, ContinuousOn (fun u => X u ω) (Icc c T) → X c ω ∈ F → ∀ u, c ≤ u → u ≤ σ ω → X u ω ∈ F := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set A : Ω → Set ℝ≥0 := fun ω => insert T {r | r ∈ D ∧ c ≤ r ∧ r ≤ T ∧ X r ω ∉ F} with hA
  have hne : ∀ ω, (A ω).Nonempty := fun ω => insert_nonempty _ _
  have hbdd : ∀ ω, BddBelow (A ω) := fun ω => OrderBot.bddBelow _
  have hle : ∀ ω, sInf (A ω) ≤ T := fun ω => csInf_le (hbdd ω) (mem_insert _ _)
  have hge : ∀ ω, c ≤ sInf (A ω) := fun ω => le_csInf (hne ω) fun r hr => by
    rcases mem_insert_iff.1 hr with rfl | hr
    · exact hcT
    · exact hr.2.1
  refine ⟨fun ω => sInf (A ω), ?_, fun ω => ⟨hge ω, hle ω⟩, fun ω s hs h => ?_, fun ω hc h0 u hcu hu => ?_⟩
  · refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i => ℱ.le_rightCont i _ ?_
    have e : {ω | ((sInf (A ω) : ℝ≥0) : WithTop ℝ≥0) < (i : WithTop ℝ≥0)} =
        {_ω | T < i} ∪ ⋃ r ∈ D, {ω | r < i ∧ c ≤ r ∧ r ≤ T ∧ X r ω ∉ F} := by
      ext ω
      rw [mem_ofPred_eq, WithTop.coe_lt_coe, csInf_lt_iff (hbdd ω) (hne ω)]
      simp only [hA, mem_union, mem_iUnion, mem_insert_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨r, rfl | hr, hri⟩
        · exact Or.inl hri
        · exact Or.inr ⟨r, hr.1, hri, hr.2⟩
      · rintro (h | ⟨r, hr, hri, hcr, hrT⟩)
        · exact ⟨T, Or.inl rfl, h⟩
        · exact ⟨r, Or.inr ⟨hr, hcr, hrT⟩, hri⟩
    rw [e]
    refine (MeasurableSet.const _).union (MeasurableSet.biUnion hDc fun r _ => ?_)
    by_cases h : r < i ∧ c ≤ r ∧ r ≤ T
    · have e2 : {ω | r < i ∧ c ≤ r ∧ r ≤ T ∧ X r ω ∉ F} = X r ⁻¹' Fᶜ := by
        ext ω
        simp [h.1, h.2.1, h.2.2]
      rw [e2]
      exact ℱ.mono h.1.le _ (hX r h.2.1 hF.measurableSet.compl)
    · have e2 : {ω | r < i ∧ c ≤ r ∧ r ≤ T ∧ X r ω ∉ F} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => h ⟨hω.1, hω.2.1, hω.2.2.1⟩
      rw [e2]
      exact @MeasurableSet.empty _ (ℱ i)
  · refine le_csInf (hne ω) fun r hr => ?_
    rcases mem_insert_iff.1 hr with rfl | hr
    · exact hs
    · exact le_of_lt (not_le.1 fun hrs => hr.2.2.2 (h r hr.2.1 hrs))
  · rcases eq_or_lt_of_le hcu with rfl | hcu'
    · exact h0
    have huT : u ≤ T := hu.trans (hle ω)
    have hin : Ioo c u ∩ D ⊆ Icc c u ∩ (fun v => X v ω) ⁻¹' F := by
      intro r hr
      refine ⟨Ioo_subset_Icc_self hr.1, ?_⟩
      by_contra hrF
      have hrlt : r < sInf (A ω) := lt_of_lt_of_le hr.1.2 hu
      exact not_le.2 hrlt (csInf_le (hbdd ω)
        (mem_insert_of_mem _ ⟨hr.2, hr.1.1.le, (hrlt.trans_le (hle ω)).le, hrF⟩))
    have hcl : IsClosed (Icc c u ∩ (fun v => X v ω) ⁻¹' F) :=
      (hc.mono (Icc_subset_Icc_right huT)).preimage_isClosed_of_isClosed isClosed_Icc hF
    have h1 : Ioo c u ⊆ closure (Ioo c u ∩ D) := hDd.open_subset_closure_inter isOpen_Ioo
    have h2 : closure (Ioo c u) ⊆ Icc c u ∩ (fun v => X v ω) ⁻¹' F :=
      closure_minimal (h1.trans (closure_minimal hin hcl)) hcl
    exact (h2 (by rw [closure_Ioo hcu'.ne]; exact right_mem_Icc.2 hcu)).2

/-- The stop `σ` on an `ℱ_c`-event `A` and the start `c` off it is again an `ℱ₊`-stopping time, if `σ ≥ c` (the stretch with a
failed start is stopped at once). -/
lemma isStoppingTime_piecewise {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0))) {c : ℝ≥0} (hc : ∀ ω, c ≤ σ ω) {A : Set Ω}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet[ℱ c] A) :
    IsStoppingTime ℱ.rightCont (fun ω => ((if ω ∈ A then σ ω else c : ℝ≥0) : WithTop ℝ≥0)) := by
  intro i
  by_cases hci : c ≤ i
  · have e : {ω | ((if ω ∈ A then σ ω else c : ℝ≥0) : WithTop ℝ≥0) ≤ i} =
        (A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ i}) ∪ Aᶜ := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [hω]
      · simp only [hω, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, not_false_eq_true, or_true,
          iff_true]
        exact WithTop.coe_le_coe.2 hci
    rw [e]
    have hA' : MeasurableSet[ℱ.rightCont i] A := ℱ.le_rightCont i _ (ℱ.mono hci _ hA)
    exact (hA'.inter (hσ i)).union hA'.compl
  · have e : {ω | ((if ω ∈ A then σ ω else c : ℝ≥0) : WithTop ℝ≥0) ≤ i} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hci ?_
      have h : (if ω ∈ A then σ ω else c : ℝ≥0) ≤ i := WithTop.coe_le_coe.1 hω
      by_cases hωA : ω ∈ A
      · simp only [hωA, ↓reduceIte] at h
        exact (hc ω).trans h
      · simpa only [hωA, ↓reduceIte] using h
    rw [e]
    exact @MeasurableSet.empty _ (ℱ.rightCont i)

end QD.M8Tail
