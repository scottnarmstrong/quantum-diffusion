module

public import QD.Defs.M5.Graphs
public import QD.Defs.M1.Lattice
public import QD.Defs.Model.Lattice

/-!
# The geometry of stars

proof of Proposition 9.2: "The star of a site consists of the site and its neighbors. Even at a corner it contains at least
four sites." In a cube of side at least two every site has a neighbour in each coordinate direction. Triples in the star of a site,
avoiding a prescribed other site; three neighbours of `x`; all of these lie within two steps of `x`, hence in a local region of `x`.
-/

@[expose] public section

namespace QD.M5Directions

open Finset

lemma mem_cube_iff {a p : Fin 3 → ℤ} {n : ℕ} : p ∈ cube a n ↔ ∀ i, a i + 1 ≤ p i ∧ p i ≤ a i + n := by
  simp only [cube, box, Finset.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, h2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

/-- A local region in a cube of side `n` forces `n ≥ 4 ≥ 2`. -/
lemma two_le_side {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) {x : Fin 3 → ℤ} {Ω : Finset (Fin 3 → ℤ)}
    (h : M5.IsLocalRegion Λ x Ω) : 2 ≤ n := by
  obtain ⟨a, rfl⟩ := hΛ
  obtain ⟨-, -, -, m, a', k, hk, -⟩ := h
  obtain ⟨hk4, hsub⟩ := hk 0
  have hP : (fun i => a' 0 i + 1) ∈ cube (a' 0) (k 0) := mem_cube_iff.2 fun i => ⟨le_rfl, by omega⟩
  have hQ : (fun i => a' 0 i + (k 0 : ℤ)) ∈ cube (a' 0) (k 0) := mem_cube_iff.2 fun i => ⟨by omega, le_rfl⟩
  have h1 := (mem_cube_iff.1 (hsub hP) 0).1
  have h2 := (mem_cube_iff.1 (hsub hQ) 0).2
  omega

/-- The direction of the chosen neighbour in the coordinate `i`. -/
def sg (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  if p + Pi.single i 1 ∈ Λ then 1 else -1

/-- The chosen neighbour of `p` in the coordinate `i`. -/
def nb (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : Fin 3 → ℤ :=
  p + Pi.single i (sg Λ p i)

lemma abs_sg (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : |sg Λ p i| = 1 := by
  unfold sg
  split_ifs <;> simp

lemma nb_apply (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i j : Fin 3) :
    nb Λ p i j = p j + if j = i then sg Λ p i else 0 := by
  simp only [nb, Pi.add_apply, Pi.single_apply]

lemma nb_mem {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : 2 ≤ n) {p : Fin 3 → ℤ} (hp : p ∈ Λ)
    (i : Fin 3) : nb Λ p i ∈ Λ := by
  obtain ⟨a, rfl⟩ := hΛ
  by_cases h : p + Pi.single i 1 ∈ cube a n
  · simp [nb, sg, h]
  · have hpi := mem_cube_iff.1 hp
    have hi : a i + n < p i + 1 := by
      by_contra hc
      push Not at hc
      refine h (mem_cube_iff.2 fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same]
        constructor <;> linarith [hpi j]
      · simp only [Pi.add_apply, Pi.single_apply, hj, ↓reduceIte, add_zero]
        exact hpi j
    have hsg : sg (cube a n) p i = -1 := by simp [sg, h]
    refine mem_cube_iff.2 fun j => ?_
    rw [nb_apply, hsg]
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      have := hpi j
      constructor <;> omega
    · simp only [hj, ↓reduceIte, add_zero]
      exact hpi j

lemma sum_abs_single (i : Fin 3) (s : ℤ) : ∑ j, |(Pi.single i s : Fin 3 → ℤ) j| = |s| := by
  fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply]

lemma sum_natAbs_single (i : Fin 3) (s : ℤ) : ∑ j, ((Pi.single i s : Fin 3 → ℤ) j).natAbs = s.natAbs := by
  fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply]

lemma isNNBond_nb (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : IsNNBond p (nb Λ p i) := by
  have e : ∀ j, (p j - nb Λ p i j).natAbs = ((Pi.single i (sg Λ p i) : Fin 3 → ℤ) j).natAbs := fun j => by
    simp only [nb, Pi.add_apply, sub_add_cancel_left, Int.natAbs_neg]
  unfold IsNNBond
  simp only [e, sum_natAbs_single]
  have := abs_sg Λ p i
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

lemma nb_ne_self (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : nb Λ p i ≠ p := by
  intro h
  have := congrFun h i
  rw [nb_apply] at this
  have h1 := abs_sg Λ p i
  simp only [↓reduceIte, add_eq_left] at this
  rw [this] at h1
  simp at h1

lemma nb_ne_nb (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) {i j : Fin 3} (hij : i ≠ j) : nb Λ p i ≠ nb Λ p j := by
  intro h
  have := congrFun h i
  rw [nb_apply, nb_apply] at this
  have h1 := abs_sg Λ p i
  simp only [↓reduceIte, hij, add_zero, add_eq_left] at this
  rw [this] at h1
  simp at h1

/-- At most one coordinate leads from `p` to a given site. -/
lemma nb_eq_unique (Λ : Finset (Fin 3 → ℤ)) (p q : Fin 3 → ℤ) {i j : Fin 3} (hi : nb Λ p i = q) (hj : nb Λ p j = q) :
    i = j := by
  by_contra hij
  exact nb_ne_nb Λ p hij (hi.trans hj.symm)

lemma norm1_sub_nb (Λ : Finset (Fin 3 → ℤ)) (p : Fin 3 → ℤ) (i : Fin 3) : Site.norm1 (p - nb Λ p i) = 1 := by
  have e : p - nb Λ p i = -Pi.single i (sg Λ p i) := by
    simp only [nb, sub_add_cancel_left]
  rw [e, Site.norm1]
  simp only [Pi.neg_apply, abs_neg, sum_abs_single, abs_sg]

lemma norm1_add_le (a b : Fin 3 → ℤ) : Site.norm1 (a + b) ≤ Site.norm1 a + Site.norm1 b := by
  simp only [Site.norm1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma norm1_sub_comm (a b : Fin 3 → ℤ) : Site.norm1 (a - b) = Site.norm1 (b - a) := by
  simp only [Site.norm1, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

lemma norm1_of_bond {p q : Fin 3 → ℤ} (h : IsNNBond p q ∨ IsNNBond q p) : Site.norm1 (p - q) = 1 := by
  have key : ∀ a b : Fin 3 → ℤ, IsNNBond a b → Site.norm1 (a - b) = 1 := fun a b hab => by
    unfold IsNNBond at hab
    simp only [Site.norm1, Pi.sub_apply]
    have : ((∑ i, (a i - b i).natAbs : ℕ) : ℤ) = 1 := by exact_mod_cast hab
    rw [← this]
    push_cast
    rfl
  rcases h with h | h
  · exact key p q h
  · rw [norm1_sub_comm]
    exact key q p h

section Subtype

variable {Λ : Finset (Fin 3 → ℤ)} {n : ℕ}

lemma adj_nb (hΛ : IsCubeOfSide Λ n) (hn : 2 ≤ n) (y : Λ) (i : Fin 3) :
    (nnGraph Λ).Adj y ⟨nb Λ y.1 i, nb_mem hΛ hn y.2 i⟩ := by
  rw [nnGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => nb_ne_self Λ y.1 i (congrArg Subtype.val h).symm, Or.inl (isNNBond_nb Λ y.1 i)⟩

lemma card_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]),
    Finset.card_singleton]

/-- A triple in the star of `y` avoiding a site `q ≠ y`: `y` and two of its neighbours. -/
lemma exists_triple (hΛ : IsCubeOfSide Λ n) (hn : 2 ≤ n) (y : Λ) (q : Fin 3 → ℤ) (hq : q ≠ y.1) :
    ∃ A : Finset Λ, A.card = 3 ∧ ∀ w ∈ A, (w = y ∨ (nnGraph Λ).Adj y w) ∧ w.1 ≠ q ∧ Site.norm1 (y.1 - w.1) ≤ 1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ : ∃ j k : Fin 3, j ≠ k ∧ nb Λ y.1 j ≠ q ∧ nb Λ y.1 k ≠ q := by
    by_cases h0 : nb Λ y.1 0 = q
    · refine ⟨1, 2, by decide, fun h => ?_, fun h => ?_⟩
      · exact absurd (nb_eq_unique Λ _ _ h0 h) (by decide)
      · exact absurd (nb_eq_unique Λ _ _ h0 h) (by decide)
    · by_cases h1 : nb Λ y.1 1 = q
      · exact ⟨0, 2, by decide, h0, fun h => absurd (nb_eq_unique Λ _ _ h1 h) (by decide)⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
  set wj : Λ := ⟨nb Λ y.1 j, nb_mem hΛ hn y.2 j⟩
  set wk : Λ := ⟨nb Λ y.1 k, nb_mem hΛ hn y.2 k⟩
  have hyj : y ≠ wj := fun h => nb_ne_self Λ y.1 j (congrArg Subtype.val h).symm
  have hyk : y ≠ wk := fun h => nb_ne_self Λ y.1 k (congrArg Subtype.val h).symm
  have hjk' : wj ≠ wk := fun h => nb_ne_nb Λ y.1 hjk (congrArg Subtype.val h)
  refine ⟨{y, wj, wk}, card_three hyj hyk hjk', fun w hw => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨Or.inl rfl, Ne.symm hq, by simp [Site.norm1]⟩
  · exact ⟨Or.inr (adj_nb hΛ hn y j), hj, (norm1_sub_nb Λ _ _).le⟩
  · exact ⟨Or.inr (adj_nb hΛ hn y k), hk, (norm1_sub_nb Λ _ _).le⟩

/-- Three neighbours of `x`. -/
lemma exists_three_nbrs (hΛ : IsCubeOfSide Λ n) (hn : 2 ≤ n) (x : Λ) :
    ∃ A : Finset Λ, A.card = 3 ∧ ∀ w ∈ A, (nnGraph Λ).Adj x w := by
  set w : Fin 3 → Λ := fun i => ⟨nb Λ x.1 i, nb_mem hΛ hn x.2 i⟩
  have hne : ∀ i j, i ≠ j → w i ≠ w j := fun i j hij h => nb_ne_nb Λ x.1 hij (congrArg Subtype.val h)
  refine ⟨{w 0, w 1, w 2}, card_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)), fun v hv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> exact adj_nb hΛ hn x _

lemma norm1_of_adj {x y : Λ} (h : (nnGraph Λ).Adj x y) : Site.norm1 (x.1 - y.1) = 1 := by
  rw [nnGraph, SimpleGraph.fromRel_adj] at h
  exact norm1_of_bond h.2

/-- A site of `Λ` within two steps of `x` lies in a local region of `x`. -/
lemma mem_region {x : Λ} {Ω : Finset (Fin 3 → ℤ)} (hΩ : M5.IsLocalRegion Λ x.1 Ω) {w : Λ}
    (hw : Site.norm1 (x.1 - w.1) ≤ 2) : w ∈ Ω.subtype (· ∈ Λ) :=
  Finset.mem_subtype.2 (hΩ.2.2.1 w.1 w.2 hw)

lemma norm1_two {x y w : Λ} (hy : Site.norm1 (x.1 - y.1) ≤ 1) (hw : Site.norm1 (y.1 - w.1) ≤ 1) :
    Site.norm1 (x.1 - w.1) ≤ 2 := by
  have := norm1_add_le (x.1 - y.1) (y.1 - w.1)
  rw [sub_add_sub_cancel] at this
  linarith

end Subtype

end QD.M5Directions
