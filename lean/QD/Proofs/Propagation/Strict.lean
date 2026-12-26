module

public import QD.Lib.RegularStop

/-!
# Proposition 11.1, Step 3: strict inequalities give no exit

Source: ("Consequently every inequality that could cause an exit is strict ... continuity ... give the
assertion through `s_fin`"). For the exit time `exitNN` of a closed condition `X_t ∈ F` along a path continuous on
`[s_in, s_fin]`: if the path starts in `F`, and lies in the interior of `F` at every time up to which it has stayed in `F`, then
the exit is `s_fin`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Ω E : Type} [TopologicalSpace E]

/-- **No exit.** If the path stays in `F` a little after every time up to which it has stayed in `F`, the exit time is `s_fin`. -/
theorem exitNN_eq_of_eventually {sIn sF : ℝ≥0} (hs : sIn ≤ sF) {X : ℝ≥0 → Ω → E} {F : Set E} (hF : IsClosed F) {ω : Ω}
    (hcont : ContinuousOn (fun u => X u ω) (Icc sIn sF)) (hstart : X sIn ω ∈ F)
    (hstrict : ∀ t, sIn ≤ t → t < sF → (∀ u, sIn ≤ u → u ≤ t → X u ω ∈ F) → ∀ᶠ u in 𝓝[≥] t, X u ω ∈ F) :
    exitNN sIn sF X F ω = sF := by
  obtain ⟨hσ0, hσ1⟩ := exitNN_mem X F ω hs
  set σ := exitNN sIn sF X F ω with hσdef
  by_contra hne
  have hlt : σ < sF := lt_of_le_of_ne hσ1 hne
  -- the path is in `F` up to and including `σ`
  have hσF : X σ ω ∈ F := by
    rcases eq_or_lt_of_le hσ0 with h | h
    · rw [← h]
      exact hstart
    · have hc : ContinuousWithinAt (fun u => X u ω) (Iio σ) σ :=
        (hcont σ ⟨hσ0, hσ1⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.2 ⟨Ioi sIn, isOpen_Ioi, h, fun u ⟨h1, h2⟩ => ⟨le_of_lt h1, (le_of_lt h2).trans hσ1⟩⟩)
      have hne' : (𝓝[<] σ).NeBot := nhdsLT_neBot_of_exists_lt ⟨sIn, h⟩
      refine hF.mem_of_tendsto hc ?_
      filter_upwards [Ioo_mem_nhdsLT h] with u hu
      exact mem_of_lt_exitNN hs hu.1.le hu.2
  have hall : ∀ u, sIn ≤ u → u ≤ σ → X u ω ∈ F := fun u h1 h2 =>
    (eq_or_lt_of_le h2).elim (fun e => e ▸ hσF) fun h => mem_of_lt_exitNN hs h1 h
  have hev : ∀ᶠ u in 𝓝[≥] σ, X u ω ∈ F ∧ u < sF := by
    filter_upwards [hstrict σ hσ0 hlt hall, Ico_mem_nhdsGE hlt] with u h1 h2
    exact ⟨h1, h2.2⟩
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
  obtain ⟨s, hs1, hs2⟩ := exists_between (mem_Ioi.1 hv)
  have hsF : s < sF := (hsub ⟨hs1.le, hs2⟩).2
  have hle : s ≤ σ := by
    refine le_exitNN hs hsF.le fun t h1 h2 => ?_
    rcases lt_or_ge t σ with h | h
    · exact mem_of_lt_exitNN hs h1 h
    · exact (hsub ⟨h, lt_of_le_of_lt h2 hs2⟩).1
  exact absurd hs1 (not_lt.2 hle)

end QD.Propagation
