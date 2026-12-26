module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic

/-!
# Lemma 13.10: the grid of the stretches (G4'-c)

Source: ("until `h` reaches `n_obs` use the operator bound ... thereafter integrate the upper drift"):
the stretches are cut at the correction times and at the times `s_j*` where `h_j = n_obs`. Abstract form: a finite set `T` of
reals, listed increasingly as `a 0 < a 1 < … < a K` and then constant (`a i = a K` for `i ≥ K`). Consecutive points have no
point of `T` strictly between them (`not_mem_between`), and every point of `T` is listed (`exists_eq_grid`).
-/

@[expose] public section

open Set

namespace QD.M8Square

/-- The points of a finite set of reals in increasing order, constant after the last one. -/
noncomputable def grid (T : Finset ℝ) (i : ℕ) : ℝ :=
  if h : 0 < T.card then T.orderEmbOfFin rfl ⟨min i (T.card - 1), by omega⟩ else 0

variable {T : Finset ℝ}

lemma grid_of_lt (h : 0 < T.card) {i : ℕ} (hi : i < T.card) :
    grid T i = T.orderEmbOfFin rfl ⟨i, hi⟩ := by
  simp only [grid, h, ↓reduceDIte]
  congr
  omega

lemma grid_of_ge (h : 0 < T.card) {i : ℕ} (hi : T.card - 1 ≤ i) : grid T i = grid T (T.card - 1) := by
  simp only [grid, h, ↓reduceDIte]
  congr 2
  omega

lemma grid_mem (h : 0 < T.card) (i : ℕ) : grid T i ∈ T := by
  simp only [grid, h, ↓reduceDIte]
  exact Finset.orderEmbOfFin_mem _ _ _

lemma grid_zero (hT : T.Nonempty) : grid T 0 = T.min' hT := by
  rw [grid_of_lt (Finset.card_pos.2 hT) (Finset.card_pos.2 hT), Finset.orderEmbOfFin_zero rfl]

lemma grid_last (hT : T.Nonempty) : grid T (T.card - 1) = T.max' hT := by
  have h := Finset.card_pos.2 hT
  rw [grid_of_lt h (by omega), Finset.orderEmbOfFin_last rfl h]

lemma grid_monotone : Monotone (grid T) := by
  intro i k hik
  by_cases h : 0 < T.card
  · simp only [grid, h, ↓reduceDIte]
    exact (T.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (min_le_min_right _ hik))
  · simp only [grid, h, ↓reduceDIte, le_refl]

lemma grid_lt_succ (h : 0 < T.card) {i : ℕ} (hi : i + 1 < T.card) : grid T i < grid T (i + 1) := by
  rw [grid_of_lt h (by omega), grid_of_lt h hi]
  exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))

/-- Every point of `T` is listed. -/
lemma exists_eq_grid {x : ℝ} (hx : x ∈ T) : ∃ i, i < T.card ∧ grid T i = x := by
  have h : 0 < T.card := Finset.card_pos.2 ⟨x, hx⟩
  have hx' : x ∈ Set.range (T.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨⟨k, hk⟩, e⟩ := hx'
  exact ⟨k, hk, (grid_of_lt h hk).trans e⟩

/-- **No point of `T` lies strictly between consecutive grid points.** -/
lemma not_mem_between {i : ℕ} {x : ℝ} (hx : x ∈ T) : ¬ (grid T i < x ∧ x < grid T (i + 1)) := by
  rintro ⟨h1, h2⟩
  have h : 0 < T.card := Finset.card_pos.2 ⟨x, hx⟩
  obtain ⟨k, hk, rfl⟩ := exists_eq_grid hx
  rcases lt_or_ge i k with hik | hik
  · exact absurd (grid_monotone (Nat.succ_le_of_lt hik)) (not_le.2 h2)
  · exact absurd (grid_monotone hik) (not_le.2 h1)

/-- The grid lies between the least and the greatest point of `T`. -/
lemma grid_mem_Icc (hT : T.Nonempty) (i : ℕ) : grid T i ∈ Icc (T.min' hT) (T.max' hT) :=
  ⟨T.min'_le _ (grid_mem (Finset.card_pos.2 hT) i), T.le_max' _ (grid_mem (Finset.card_pos.2 hT) i)⟩

lemma grid_eq_max (hT : T.Nonempty) {i : ℕ} (hi : T.card - 1 ≤ i) : grid T i = T.max' hT := by
  rw [grid_of_ge (Finset.card_pos.2 hT) hi, grid_last hT]

end QD.M8Square
