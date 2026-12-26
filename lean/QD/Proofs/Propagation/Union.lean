module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Proposition 11.1, Step 3: the conditional union bound

Source: ("The sum of the conditional failure bounds is at most ..."). If the failure event is
covered, up to a null set, by finitely many events `Eᵢ` with `P(A ∩ Eᵢ) ≤ bᵢ P(A)`, then `P(A ∩ failure) ≤ (∑ bᵢ) P(A)`.
-/

@[expose] public section

open MeasureTheory

namespace QD.Propagation

/-- **Conditional union bound.** -/
lemma union_bound {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A F N : Set Ω} (s : Finset ι) (E : ι → Set Ω)
    (b : ι → ℝ) {B : ℝ} (hcover : F ⊆ N ∪ ⋃ i ∈ s, E i) (hN : P N = 0)
    (hE : ∀ i ∈ s, P (A ∩ E i) ≤ ENNReal.ofReal (b i) * P A) (hb : ∀ i ∈ s, 0 ≤ b i) (hsum : ∑ i ∈ s, b i ≤ B) :
    P (A ∩ F) ≤ ENNReal.ofReal B * P A := by
  have h1 : A ∩ F ⊆ N ∪ ⋃ i ∈ s, A ∩ E i := by
    intro ω ⟨hA, hF⟩
    rcases hcover hF with h | h
    · exact Or.inl h
    · right
      simp only [Set.mem_iUnion] at h ⊢
      obtain ⟨i, hi, h⟩ := h
      exact ⟨i, hi, hA, h⟩
  calc P (A ∩ F) ≤ P (N ∪ ⋃ i ∈ s, A ∩ E i) := measure_mono h1
    _ ≤ P N + P (⋃ i ∈ s, A ∩ E i) := measure_union_le _ _
    _ ≤ 0 + ∑ i ∈ s, P (A ∩ E i) := by rw [hN]; exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (b i) * P A := by rw [zero_add]; exact Finset.sum_le_sum hE
    _ = ENNReal.ofReal (∑ i ∈ s, b i) * P A := by rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg hb]
    _ ≤ ENNReal.ofReal B * P A := by gcongr

end QD.Propagation
