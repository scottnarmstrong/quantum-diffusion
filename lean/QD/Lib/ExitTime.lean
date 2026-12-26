module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Library: the exit time from a closed set, tested on a countable dense set of times

For an `ℱ`-adapted process `X` and a closed set `F`, the infimum over `T` and the times `r ≤ T` of a countable dense set with
`X r ∉ F` is an `ℱ₊`-stopping time. No regularity of the paths is needed for the stopping property; the paths which are
continuous stay in `F` up to it. (Moved from the proof of `M6TraceClaim`.)
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace QD.Lib.ExitTime

/-- The exit time from a closed set `F` before `T`, tested on a countable dense set of times: a stopping time for `ℱ₊`, not
before any `s ≤ T` up to which the path stays in `F`, and a continuous path started in `F` stays in `F` up to it. -/
theorem exists_exit {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → E) (hX : ∀ t, Measurable[ℱ t] (X t))
    (F : Set E) (hF : IsClosed F) (T : ℝ≥0) :
    ∃ σ : Ω → ℝ≥0, IsStoppingTime ℱ.rightCont (fun ω => (σ ω : WithTop ℝ≥0)) ∧
      (∀ ω s, s ≤ T → (∀ u ≤ s, X u ω ∈ F) → s ≤ σ ω) ∧
      ∀ ω, Continuous (fun u => X u ω) → X 0 ω ∈ F → ∀ u ≤ σ ω, X u ω ∈ F := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set A : Ω → Set ℝ≥0 := fun ω => insert T {r | r ∈ D ∧ r ≤ T ∧ X r ω ∉ F} with hA
  have hne : ∀ ω, (A ω).Nonempty := fun ω => insert_nonempty _ _
  have hbdd : ∀ ω, BddBelow (A ω) := fun ω => OrderBot.bddBelow _
  have hle : ∀ ω, sInf (A ω) ≤ T := fun ω => csInf_le (hbdd ω) (mem_insert _ _)
  refine ⟨fun ω => sInf (A ω), ?_, fun ω s hs h => ?_, fun ω hc h0 u hu => ?_⟩
  · refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun i => ℱ.le_rightCont i _ ?_
    have e : {ω | ((sInf (A ω) : ℝ≥0) : WithTop ℝ≥0) < (i : WithTop ℝ≥0)} =
        {_ω | T < i} ∪ ⋃ r ∈ D, {ω | r < i ∧ r ≤ T ∧ X r ω ∉ F} := by
      ext ω
      rw [mem_ofPred_eq, WithTop.coe_lt_coe, csInf_lt_iff (hbdd ω) (hne ω)]
      simp only [hA, mem_union, mem_iUnion, mem_insert_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨r, rfl | hr, hri⟩
        · exact Or.inl hri
        · exact Or.inr ⟨r, hr.1, hri, hr.2⟩
      · rintro (h | ⟨r, hr, hri, hrT⟩)
        · exact ⟨T, Or.inl rfl, h⟩
        · exact ⟨r, Or.inr ⟨hr, hrT⟩, hri⟩
    rw [e]
    refine (MeasurableSet.const _).union (MeasurableSet.biUnion hDc fun r _ => ?_)
    by_cases h : r < i ∧ r ≤ T
    · have e2 : {ω | r < i ∧ r ≤ T ∧ X r ω ∉ F} = X r ⁻¹' Fᶜ := by
        ext ω
        simp [h.1, h.2]
      rw [e2]
      exact ℱ.mono h.1.le _ (hX r hF.measurableSet.compl)
    · have e2 : {ω | r < i ∧ r ≤ T ∧ X r ω ∉ F} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => h ⟨hω.1, hω.2.1⟩
      rw [e2]
      exact @MeasurableSet.empty _ (ℱ i)
  · refine le_csInf (hne ω) fun r hr => ?_
    rcases mem_insert_iff.1 hr with rfl | hr
    · exact hs
    · exact le_of_lt (not_le.1 fun hrs => hr.2.2 (h r hrs))
  · rcases eq_or_ne u 0 with rfl | hu0
    · exact h0
    have hin : Iio u ∩ D ⊆ (fun v => X v ω) ⁻¹' F := by
      intro r hr
      by_contra hrF
      have hrlt : r < sInf (A ω) := lt_of_lt_of_le hr.1 hu
      exact not_le.2 hrlt (csInf_le (hbdd ω) (mem_insert_of_mem _ ⟨hr.2, (hrlt.trans_le (hle ω)).le, hrF⟩))
    have h1 : Iio u ⊆ closure (Iio u ∩ D) := hDd.open_subset_closure_inter isOpen_Iio
    have h2 : closure (Iio u) ⊆ (fun v => X v ω) ⁻¹' F :=
      closure_minimal (h1.trans (closure_minimal hin (hF.preimage hc))) (hF.preimage hc)
    have h3 : (Iio u).Nonempty := ⟨⊥, bot_lt_iff_ne_bot.2 hu0⟩
    exact h2 (by rw [closure_Iio' h3]; exact self_mem_Iic)

end QD.Lib.ExitTime
