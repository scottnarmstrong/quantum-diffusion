module

public import QD.Proofs.Propagation.BadStep2Data
public import QD.Proofs.Propagation.BadMoment
public import QD.Lib.M6Path

/-!
# Proposition 11.1, Step 2: the patch of one doubling interval

For the doubling interval `[s_a, s_b]`, the paths which do not reach it inside the set of the
stop (`σ < s_a`, the null set `N` of the regularization, or a start outside `F`) form the patch set `K`, known at `s_a`; there
the input is replaced by the one of a path `ωp` which reaches it. On `K` the live window `[s_a, s_a ∨ (s_b ∧ σ)]` is `{s_a}`. At
every live time the patched input is the input of a path whose state is in `F` (`patch_live`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The window of a doubling interval is a stopping time. -/
lemma isStoppingTime_window {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0))
    (sa sb : ℝ≥0) : IsStoppingTime ℱ fun ω => (window sa sb σ ω : WithTop ℝ≥0) := by
  have h1 := isStoppingTime_min (isStoppingTime_const ℱ sb) hσ
  have h2 : IsStoppingTime ℱ fun ω => max ((sa : ℝ≥0) : WithTop ℝ≥0) ((min sb (σ ω) : ℝ≥0) : WithTop ℝ≥0) :=
    (isStoppingTime_const ℱ sa).max h1
  have e : (fun ω => (window sa sb σ ω : WithTop ℝ≥0)) =
      fun ω => max ((sa : ℝ≥0) : WithTop ℝ≥0) ((min sb (σ ω) : ℝ≥0) : WithTop ℝ≥0) :=
    funext fun ω => WithTop.coe_max _ _
  rw [e]
  exact h2

/-- The patch set of the interval starting at `s_a`. -/
def patchSet (sJ sa : ℝ≥0) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (F : Set (State (Λ × Fin M)))
    (N : Set Ω) (σ : Ω → ℝ≥0) : Set Ω :=
  {ω | σ ω < sa} ∪ ({ω | stateFrom sJ H sJ ω ∉ F} ∪ N)

variable {sJ sF sa sb : ℝ≥0} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {F : Set (State (Λ × Fin M))}
  {N : Set Ω} {σ : Ω → ℝ≥0} {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
  {V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma measurableSet_patchSet {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (hσ : IsStoppingTime (filt₂ P ℱ)
    fun ω => (σ ω : WithTop ℝ≥0)) (hJa : sJ ≤ sa) (hH : Measurable[filt₂ P ℱ sJ] (H sJ)) (hF : IsClosed F)
    (hN : MeasurableSet N) (hN0 : P N = 0) : MeasurableSet[filt₂ P ℱ sa] (patchSet sJ sa H F N σ) := by
  refine MeasurableSet.union ?_ ((filt₂ P ℱ).mono hJa _ (measurableSet_patch hH hF hN hN0))
  have h := hσ.measurableSet_lt sa
  have e : {ω | σ ω < sa} = {ω | (σ ω : WithTop ℝ≥0) < sa} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_lt_coe]
  rw [e]
  exact h

/-- Off the patch set the path reaches `s_a` inside the set of the stop. -/
lemma not_mem_patchSet {ω : Ω} (h : ω ∉ patchSet sJ sa H F N σ) :
    sa ≤ σ ω ∧ ω ∉ N ∧ state sJ H sJ ω ∈ F := by
  simp only [patchSet, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at h
  exact ⟨h.1, h.2.2, by rw [← stateFrom_of_le le_rfl]; exact h.2.1⟩

/-- On the patch set the stop is at most `s_a`. -/
lemma le_of_mem_patchSet (hJa : sJ ≤ sa)
    (hσN : ∀ ω, (ω ∈ N ∨ state sJ H sJ ω ∉ F) → σ ω = sJ) {ω : Ω}
    (h : ω ∈ patchSet sJ sa H F N σ) : σ ω ≤ sa := by
  rcases h with h | h | h
  · exact le_of_lt h
  · have h' : stateFrom sJ H sJ ω ∉ F := h
    rw [stateFrom_of_le le_rfl] at h'
    rw [hσN ω (Or.inr h')]
    exact hJa
  · rw [hσN ω (Or.inl h)]
    exact hJa

/-- On the patch set the window is `{s_a}`. -/
lemma window_eq_of_mem_patchSet (hJa : sJ ≤ sa)
    (hσN : ∀ ω, (ω ∈ N ∨ state sJ H sJ ω ∉ F) → σ ω = sJ) {ω : Ω}
    (h : ω ∈ patchSet sJ sa H F N σ) : window sa sb σ ω = sa :=
  max_eq_left ((min_le_right _ _).trans (le_of_mem_patchSet hJa hσN h))

/-- **At every live time the patched input is the input of a path in `F`.** -/
lemma patch_live [DecidablePred (· ∈ patchSet sJ sa H F N σ)] (hJa : sJ ≤ sa)
    (hσN : ∀ ω, (ω ∈ N ∨ state sJ H sJ ω ∉ F) → σ ω = sJ)
    (hσF : ∀ ω, state sJ H sJ ω ∈ F → ∀ t, sJ ≤ t → t ≤ σ ω → state sJ H t ω ∈ F)
    (hHeq : ∀ ω t, H t ω = H sa ω + ∑ ι : CubeDirection Λ M,
      ((Wc ι t ω - Wc ι sa ω : ℝ) : ℂ) • V ι)
    {ωp : Ω} (hωp : ωp ∉ patchSet sJ sa H F N σ) (ω : Ω) (t : ℝ≥0) (ht1 : sa ≤ t) (ht2 : t ≤ window sa sb σ ω) :
    ∃ ω', patchInput (patchSet sJ sa H F N σ) ωp (H sa) sa Wc V t ω = H t ω' ∧ sJ ≤ t ∧ t ≤ σ ω' ∧
      state sJ H t ω' ∈ F := by
  by_cases hK : ω ∈ patchSet sJ sa H F N σ
  · have et : t = sa := le_antisymm (ht2.trans_eq (window_eq_of_mem_patchSet hJa hσN hK)) ht1
    subst et
    obtain ⟨h1, -, h3⟩ := not_mem_patchSet hωp
    refine ⟨ωp, ?_, hJa, h1, hσF ωp h3 _ hJa h1⟩
    rw [patchInput_start]
    simp only [patchStart, hK, ite_true]
  · obtain ⟨h1, -, h3⟩ := not_mem_patchSet hK
    have hw : t ≤ σ ω := ht2.trans (max_le h1 (min_le_right _ _))
    refine ⟨ω, ?_, hJa.trans ht1, hw, hσF ω h3 t (hJa.trans ht1) hw⟩
    rw [patchInput_of_notMem _ _ _ _ _ _ hK, hHeq ω t]

/-- Off the patch set and on the window with `s_a < τ` the patched input is the input. -/
lemma patch_eq [DecidablePred (· ∈ patchSet sJ sa H F N σ)] (hJa : sJ ≤ sa)
    (hσN : ∀ ω, (ω ∈ N ∨ state sJ H sJ ω ∉ F) → σ ω = sJ)
    (hHeq : ∀ ω t, H t ω = H sa ω + ∑ ι : CubeDirection Λ M,
      ((Wc ι t ω - Wc ι sa ω : ℝ) : ℂ) • V ι)
    (ωp : Ω) (ω : Ω) (t : ℝ≥0) (hlt : sa < window sa sb σ ω) :
    ω ∉ patchSet sJ sa H F N σ ∧ patchInput (patchSet sJ sa H F N σ) ωp (H sa) sa Wc V t ω = H t ω := by
  have hK : ω ∉ patchSet sJ sa H F N σ := fun hK =>
    (lt_irrefl sa) (hlt.trans_eq (window_eq_of_mem_patchSet hJa hσN hK))
  refine ⟨hK, ?_⟩
  rw [patchInput_of_notMem _ _ _ _ _ _ hK, hHeq ω t]

end QD.Propagation
