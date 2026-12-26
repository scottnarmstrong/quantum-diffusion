module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Proposition 17.1: the union bound of Step 1

"Conditionally on `𝐜`, the sum of the failure probabilities is at most `Cr^kn^{-D₀}`. … on the initial event Proposition 11.1
applies to this list with conditional failure at most `exp(-J^{0.00002})`. We intersect also with the event of
Proposition 16.3 … The total failure probability is at most `C_Dr^{-D}`."

`prob_not_event_le`: the outer measure of the complement of `A ∧ B ∧ C ∧ ∀ t ∈ 𝒯, (Gd t ∧ Ct t)` is at most
`P{¬A} + P{¬B} + P{¬C} + ∑_t (P{¬Gd t} + P{Gd t ∧ ¬Ct t})`.
-/

@[expose] public section

open MeasureTheory

namespace QD.PResponse

/-- **The union bound** (proof of Proposition 17.1). -/
theorem prob_not_event_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝒯 : Finset ι)
    (A B C : Ω → Prop) (Gd Ct : ι → Ω → Prop) :
    P {ω | ¬ (A ω ∧ B ω ∧ C ω ∧ ∀ t ∈ 𝒯, Gd t ω ∧ Ct t ω)} ≤
      P {ω | ¬ A ω} + P {ω | ¬ B ω} + P {ω | ¬ C ω} +
        ∑ t ∈ 𝒯, (P {ω | ¬ Gd t ω} + P {ω | Gd t ω ∧ ¬ Ct t ω}) := by
  have hsub : {ω | ¬ (A ω ∧ B ω ∧ C ω ∧ ∀ t ∈ 𝒯, Gd t ω ∧ Ct t ω)} ⊆
      {ω | ¬ A ω} ∪ {ω | ¬ B ω} ∪ {ω | ¬ C ω} ∪
        ⋃ t ∈ 𝒯, ({ω | ¬ Gd t ω} ∪ {ω | Gd t ω ∧ ¬ Ct t ω}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hn
    push Not at hn
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hT⟩ := hn
    exact hω ⟨hA, hB, hC, fun t ht => ⟨(hT t ht).1, (hT t ht).2 (hT t ht).1⟩⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  gcongr
  · refine (measure_union_le _ _).trans ?_
    gcongr
    exact measure_union_le _ _
  · refine (measure_biUnion_finset_le _ _).trans ?_
    gcongr with t ht
    exact measure_union_le _ _

end QD.PResponse
