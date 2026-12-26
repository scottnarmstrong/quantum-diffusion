module

public import QD.Proofs.Propagation.Union
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic

/-!
# Proposition 11.1, Step 3: the exceptional event and its conditional probability

proof of Proposition 11.1 ("The sum of the conditional failure bounds is at most
`Cn³exp(-cMJ²R⁴) + 3exp(-J^{0.00004})`"). The exceptional event is the union of a null set, the event of Proposition 11.5, and
for each parameter (at most two) the event of Proposition 8.11 and the event of the path norms of Lemma 11.2. By the
conditional union bound (`union_bound`, five events) its conditional probability is at most `3a + 2b` (`bad_bound`).
-/

@[expose] public section

open MeasureTheory

namespace QD.Propagation

/-- A member of a list of length at most two is its first or its second entry. -/
lemma eq_getD_of_mem {U : List ℂ} (hU : U.length ≤ 2) {z : ℂ} (hz : z ∈ U) : z = U.getD 0 0 ∨ z = U.getD 1 0 := by
  rcases U with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
  · simp at hz
  · simp only [List.mem_singleton] at hz
    simp [hz]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp
  · simp at hU

/-- **The conditional probability of the exceptional event.** -/
theorem bad_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {A N Ef : Set Ω} {U : List ℂ} (hU : U.length ≤ 2)
    (Ep En : ℂ → Set Ω) {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : 3 * a + 2 * b ≤ B) (hN : P N = 0)
    (hf : P (A ∩ Ef) ≤ ENNReal.ofReal a * P A) (hp : ∀ z ∈ U, P (A ∩ Ep z) ≤ ENNReal.ofReal a * P A)
    (hn : ∀ z ∈ U, P (A ∩ En z) ≤ ENNReal.ofReal b * P A) :
    P (A ∩ (N ∪ Ef ∪ ⋃ z ∈ U, (Ep z ∪ En z))) ≤ ENNReal.ofReal B * P A := by
  classical
  set Ep' : ℂ → Set Ω := fun z => if z ∈ U then Ep z else ∅ with hEp'
  set En' : ℂ → Set Ω := fun z => if z ∈ U then En z else ∅ with hEn'
  have hp' : ∀ z, P (A ∩ Ep' z) ≤ ENNReal.ofReal a * P A := fun z => by
    simp only [hEp']
    split_ifs with h
    · exact hp z h
    · simp
  have hn' : ∀ z, P (A ∩ En' z) ≤ ENNReal.ofReal b * P A := fun z => by
    simp only [hEn']
    split_ifs with h
    · exact hn z h
    · simp
  refine union_bound P (Finset.univ : Finset (Fin 5))
    ![Ef, Ep' (U.getD 0 0), Ep' (U.getD 1 0), En' (U.getD 0 0), En' (U.getD 1 0)] ![a, a, a, b, b] ?_ hN ?_ ?_ ?_
  · intro ω hω
    rcases hω with (hω | hω) | hω
    · exact Or.inl hω
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨0, Finset.mem_univ _, hω⟩)
    · obtain ⟨z, hz, hω⟩ := Set.mem_iUnion₂.1 hω
      have e1 : Ep' z = Ep z := by simp only [hEp', hz, ↓reduceIte]
      have e2 : En' z = En z := by simp only [hEn', hz, ↓reduceIte]
      right
      rcases eq_getD_of_mem hU hz with h | h <;> rcases hω with hω | hω
      · exact Set.mem_iUnion₂.2 ⟨1, Finset.mem_univ _, by rw [← h, e1]; exact hω⟩
      · exact Set.mem_iUnion₂.2 ⟨3, Finset.mem_univ _, by rw [← h, e2]; exact hω⟩
      · exact Set.mem_iUnion₂.2 ⟨2, Finset.mem_univ _, by rw [← h, e1]; exact hω⟩
      · exact Set.mem_iUnion₂.2 ⟨4, Finset.mem_univ _, by rw [← h, e2]; exact hω⟩
  · intro i _
    fin_cases i
    exacts [hf, hp' _, hp' _, hn' _, hn' _]
  · intro i _
    fin_cases i
    exacts [ha, ha, ha, hb, hb]
  · have e : ∑ i : Fin 5, ![a, a, a, b, b] i = 3 * a + 2 * b := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp
      ring
    rw [e]
    exact hsum

end QD.Propagation
