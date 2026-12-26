module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Library: sets of a σ-algebra augmented by the null sets

Every set of `m ⊔ σ{P-null measurable sets}` is `P`-a.e. equal to a set of `m`: the sets a.e. equal to a set of `m` form a
σ-algebra containing `m` and the null sets. Used for the null-set augmentation `ℱᴺ_t = ℱ_t ⊔ σ{N ∈ mΩ : P N = 0}` of a filtration.
-/

public section

open MeasureTheory Filter

namespace QD.Lib.Augmented

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Every set of `m ⊔ σ{P-null measurable sets}` is `P`-a.e. equal to a set of `m`. -/
theorem exists_ae_eq_of_measurableSet_sup (m : MeasurableSpace Ω) {s : Set Ω}
    (hs : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0}] s) :
    ∃ s₀, MeasurableSet[m] s₀ ∧ s =ᵐ[P] s₀ := by
  -- the σ-algebra of the sets `P`-a.e. equal to a set of `m`
  let hull : MeasurableSpace Ω :=
    { MeasurableSet' := fun s => ∃ s₀, MeasurableSet[m] s₀ ∧ s =ᵐ[P] s₀
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, EventuallyEqSet.rfl⟩
      measurableSet_compl := fun _ ⟨s₀, hs₀, h⟩ => ⟨s₀ᶜ, hs₀.compl, h.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose g hg h using hf
        exact ⟨⋃ i, g i, MeasurableSet.iUnion hg, EventuallyEqSet.countable_iUnion h⟩ }
  have hle : m ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0} ≤ hull := by
    refine sup_le (fun t ht => ⟨t, ht, EventuallyEqSet.rfl⟩) (MeasurableSpace.generateFrom_le ?_)
    intro N hN
    exact ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hN.2⟩
  exact hle s hs

end QD.Lib.Augmented
