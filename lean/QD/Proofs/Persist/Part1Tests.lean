module

public import QD.Proofs.Persist.Parts
public import QD.Proofs.Persist.ColumnOk
public import QD.Proofs.Persist.Part1Window

/-!
# Persistence, the column part: the tested pairs

Proposition 8.11, Definition 8.5 and the proof of Proposition 8.11. Part `1` of the tests at a time is the column
part `QD.Persist.ColumnK` for every tested pair, i.e. every family `F` (the base family `none` or a further family, only `none` with
jumps) and multi-index `k` of the order of `F` (continuation) or with `q_* ≤ |k| ≤ q_max` (jumps), with the denominators
`famGamma … F t`: `testPart_one_col` (one pair from the part), `not_testPart_one` (a failing pair where the part fails).
The pairs are indexed by `colIndex` (`(F, k)` with `F` in `famSet` and `k ∈ kBox Q`), with `colIndex_card_le`.
-/

public section

open scoped NNReal

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One tested pair** of part `1` of the tests. -/
lemma testPart_one_col {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : TestPart 1 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm)
    (F : Option (ℕ × ℝ)) (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) (k : Fin 3 → ℕ)
    (hk1 : cont = true → multiIndexAbs k = famOrd qstar F)
    (hk2 : cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) :
    ColumnK θ (heightLength (1 - t) η) S g₀ (famGamma cont L J Cd η qstar F t) k G₀ G := by
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h
    have hF' : F = none := by
      rcases hF with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    subst hF'
    exact h (famGamma false L J Cd η qstar none t, k) ((mem_jumpTested (J := J) (Cd := Cd) (η := η)).2 ⟨rfl, hk2 rfl⟩)
  · simp only [TestPart, OrbPart, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h
    refine h (famGamma true L J Cd η qstar F t, k) (mem_continuationTested.2 ⟨F, ?_, rfl, hk1 rfl⟩)
    rcases hF with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- **A failing pair** where part `1` of the tests fails. -/
lemma not_testPart_one {θ : ℝ} {cont : Bool} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J L η t sIn sFin : ℝ} {qpol qstar : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {qm : ℕ} (h : ¬ TestPart 1 θ cont S g₀ G₀ G n J L η t sIn sFin qpol qstar Cd further qm) :
    ∃ (F : Option (ℕ × ℝ)) (k : Fin 3 → ℕ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) ∧
      (cont = true → multiIndexAbs k = famOrd qstar F) ∧
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qm) ∧
      ¬ ColumnK θ (heightLength (1 - t) η) S g₀ (famGamma cont L J Cd η qstar F t) k G₀ G := by
  cases cont
  · simp only [TestPart, OrbPart, Bool.false_eq_true, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h
    push Not at h
    obtain ⟨p, hp, hcol⟩ := h
    obtain ⟨h1, h2, h3⟩ := (mem_jumpTested (J := J) (Cd := Cd) (η := η)).1 hp
    refine ⟨none, p.2, Or.inl rfl, fun h => absurd h (by decide), fun _ => ⟨h2, h3⟩, ?_⟩
    rw [← h1]
    exact hcol
  · simp only [TestPart, OrbPart, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide] at h
    push Not at h
    obtain ⟨p, hp, hcol⟩ := h
    obtain ⟨F, hF, h1, h2⟩ := (mem_continuationTested (L := L)).1 hp
    refine ⟨F, p.2, ?_, fun _ => h2, fun h => absurd h (by decide), ?_⟩
    · rcases hF with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩
    · rw [← h1]
      exact hcol

open Classical in
/-- The families of the system: the base family and the further ones (continuation), the one family (jumps). -/
noncomputable def famSet (cont : Bool) (further : List (ℕ × ℝ)) : Finset (Option (ℕ × ℝ)) :=
  if cont then insert none (further.map some).toFinset else {none}

lemma mem_famSet {cont : Bool} {further : List (ℕ × ℝ)} {F : Option (ℕ × ℝ)}
    (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) : F ∈ famSet cont further := by
  classical
  unfold famSet
  rcases hF with rfl | ⟨rfl, F', hF', rfl⟩
  · cases cont <;> simp
  · simp only [↓reduceIte, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    exact Or.inr ⟨F', hF', rfl⟩

lemma card_famSet_le (cont : Bool) (further : List (ℕ × ℝ)) :
    (famSet cont further).card ≤ further.length + 1 := by
  classical
  unfold famSet
  cases cont
  · simp
  · simp only [↓reduceIte]
    refine (Finset.card_insert_le _ _).trans ?_
    have := List.toFinset_card_le (further.map some)
    rw [List.length_map] at this
    omega

open Classical in
/-- The index of the column events: tested pairs `(F, k)` with `F ∈ famSet`, `k ∈ kBox Q`. -/
noncomputable def colIndex (cont : Bool) (qstar qmaxIn Q : ℕ) (further : List (ℕ × ℝ)) :
    Finset (Option (ℕ × ℝ) × (Fin 3 → ℕ)) :=
  (famSet cont further ×ˢ kBox Q).filter fun i => (i.1 = none ∨ (cont = true ∧ ∃ F' ∈ further, i.1 = some F')) ∧
    (cont = true → multiIndexAbs i.2 = famOrd qstar i.1) ∧
    (cont = false → qstar ≤ multiIndexAbs i.2 ∧ multiIndexAbs i.2 ≤ qmaxIn)

lemma colIndex_card_le (cont : Bool) (qstar qmaxIn Q : ℕ) (further : List (ℕ × ℝ)) :
    (colIndex cont qstar qmaxIn Q further).card ≤ (further.length + 1) * (Q + 1) ^ 3 := by
  classical
  unfold colIndex
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, card_kBox]
  exact Nat.mul_le_mul_right _ (card_famSet_le cont further)

lemma colIndex_card_le_jump (qstar qmaxIn Q : ℕ) (further : List (ℕ × ℝ)) :
    (colIndex false qstar qmaxIn Q further).card ≤ (Q + 1) ^ 3 := by
  classical
  unfold colIndex
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, card_kBox]
  unfold famSet
  simp

lemma mem_colIndex {cont : Bool} {qstar qmaxIn Q : ℕ} {further : List (ℕ × ℝ)} {F : Option (ℕ × ℝ)}
    {k : Fin 3 → ℕ} (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F'))
    (hk1 : cont = true → multiIndexAbs k = famOrd qstar F)
    (hk2 : cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmaxIn) (hQ : multiIndexAbs k ≤ Q) :
    (F, k) ∈ colIndex cont qstar qmaxIn Q further := by
  classical
  unfold colIndex
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_famSet hF, mem_kBox hQ⟩, hF, hk1, hk2⟩

lemma of_mem_colIndex {cont : Bool} {qstar qmaxIn Q : ℕ} {further : List (ℕ × ℝ)}
    {i : Option (ℕ × ℝ) × (Fin 3 → ℕ)} (hi : i ∈ colIndex cont qstar qmaxIn Q further) :
    (i.1 = none ∨ (cont = true ∧ ∃ F' ∈ further, i.1 = some F')) ∧
      (cont = true → multiIndexAbs i.2 = famOrd qstar i.1) ∧
      (cont = false → qstar ≤ multiIndexAbs i.2 ∧ multiIndexAbs i.2 ≤ qmaxIn) := by
  classical
  unfold colIndex at hi
  exact (Finset.mem_filter.1 hi).2

/-- The order of a tested family is at least `q_*`. -/
lemma le_famOrd {cont : Bool} {qstar : ℕ} {further : List (ℕ × ℝ)} (hfur : ∀ F ∈ further, qstar ≤ F.1)
    {F : Option (ℕ × ℝ)} (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) : qstar ≤ famOrd qstar F := by
  rcases hF with rfl | ⟨-, F', hF', rfl⟩
  · exact le_rfl
  · exact hfur F' hF'

/-- The order of a tested family is at most `q_* + ∑ q_F`. -/
lemma famOrd_le_sum {cont : Bool} {qstar : ℕ} {further : List (ℕ × ℝ)} {F : Option (ℕ × ℝ)}
    (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) :
    famOrd qstar F ≤ qstar + (further.map Prod.fst).sum := by
  rcases hF with rfl | ⟨-, F', hF', rfl⟩
  · exact Nat.le_add_right _ _
  · exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := Prod.fst) hF')).trans
      (Nat.le_add_left _ qstar)

/-- The constant `Cq` of a tested family is at most `Cq(q_*) + ∑ Cq(q_F)`. -/
lemma cq_le_sum {Cq : ℕ → ℝ} (hCq : ∀ q, 0 < Cq q) {cont : Bool} {qstar : ℕ} {further : List (ℕ × ℝ)}
    {F : Option (ℕ × ℝ)} (hF : F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) :
    Cq (famOrd qstar F) ≤ Cq qstar + (further.map fun F => Cq F.1).sum := by
  have h0 : ∀ x ∈ further.map fun F => Cq F.1, 0 ≤ x := by
    intro x hx
    obtain ⟨F, -, rfl⟩ := List.mem_map.1 hx
    exact (hCq _).le
  rcases hF with rfl | ⟨-, F', hF', rfl⟩
  · have := List.sum_nonneg h0
    exact le_add_of_nonneg_right this
  · exact (List.single_le_sum h0 _ (List.mem_map_of_mem (f := fun F => Cq F.1) hF')).trans
      (le_add_of_nonneg_left (hCq qstar).le)

end QD.Persist
