module

public import QD.Defs.M9.Tests
public import QD.Lib.Box
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Library: The boxes of the auxiliary partition and coordinate paths between them (§14.10)

Ranks of the parts of a partition of an interval into intervals, adjacent boxes, and the translated coordinate path.
-/

@[expose] public section

namespace QD.Lib.AltSlopes

open Finset

/-! ### One side -/

section Side

variable {lo hi : ℤ} (P : Finpartition (Finset.Icc lo hi))
  (hP : ∀ I ∈ P.parts, ∃ u v : ℤ, I = Finset.Icc u v)

include hP in
lemma part_form {I : Finset ℤ} (hI : I ∈ P.parts) : ∃ u v : ℤ, u ≤ v ∧ I = Finset.Icc u v := by
  obtain ⟨u, v, rfl⟩ := hP I hI
  exact ⟨u, v, nonempty_Icc.1 (P.nonempty_of_mem_parts hI), rfl⟩

include hP in
/-- Two different parts lie one entirely below the other. -/
lemma part_tri {I I' : Finset ℤ} (hI : I ∈ P.parts) (hI' : I' ∈ P.parts) (h : I ≠ I') :
    (∀ x ∈ I, ∀ y ∈ I', x < y) ∨ ∀ x ∈ I', ∀ y ∈ I, x < y := by
  have hd := P.disjoint hI hI' h
  obtain ⟨u, v, huv, rfl⟩ := part_form P hP hI
  obtain ⟨u', v', huv', rfl⟩ := part_form P hP hI'
  have h1 : v < u' ∨ v' < u := by
    by_contra hc
    push Not at hc
    have h1 : max u u' ∈ Finset.Icc u v := mem_Icc.2 ⟨le_max_left _ _, max_le huv hc.1⟩
    have h2 : max u u' ∈ Finset.Icc u' v' := mem_Icc.2 ⟨le_max_right _ _, max_le hc.2 huv'⟩
    exact disjoint_left.1 hd h1 h2
  rcases h1 with h1 | h1
  · left
    intro x hx y hy
    rw [mem_Icc] at hx hy
    omega
  · right
    intro x hx y hy
    rw [mem_Icc] at hx hy
    omega

lemma sideRank_lt_of_below {I I' : Finset ℤ} (hI : I ∈ P.parts) (h : ∀ x ∈ I, ∀ y ∈ I', x < y) :
    sideRank P I < sideRank P I' := by
  obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts hI
  refine card_lt_card ⟨fun J hJ => ?_, fun hc => ?_⟩
  · rw [mem_filter] at hJ ⊢
    exact ⟨hJ.1, fun x hx y hy => (hJ.2 x hx z hz).trans (h z hz y hy)⟩
  · have := (mem_filter.1 (hc (mem_filter.2 ⟨hI, h⟩))).2 z hz z hz
    exact lt_irrefl _ this

include hP in
lemma sideRank_inj {I I' : Finset ℤ} (hI : I ∈ P.parts) (hI' : I' ∈ P.parts) (h : sideRank P I = sideRank P I') :
    I = I' := by
  by_contra hne
  rcases part_tri P hP hI hI' hne with h1 | h1
  · exact (sideRank_lt_of_below P hI h1).ne h
  · exact (sideRank_lt_of_below P hI' h1).ne' h

lemma sideRank_lt_card {I : Finset ℤ} (hI : I ∈ P.parts) : sideRank P I < P.parts.card := by
  obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts hI
  refine card_lt_card ⟨filter_subset _ _, fun hc => ?_⟩
  exact lt_irrefl _ ((mem_filter.1 (hc hI)).2 z hz z hz)

include hP in
lemma sideRank_surj {r : ℕ} (hr : r < P.parts.card) : ∃ I ∈ P.parts, sideRank P I = r := by
  have h : P.parts.image (sideRank P) = range P.parts.card := by
    refine eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · obtain ⟨I, hI, rfl⟩ := mem_image.1 hs
      exact mem_range.2 (sideRank_lt_card P hI)
    · rw [card_range, card_image_of_injOn fun I hI I' hI' h => sideRank_inj P hP hI hI' h]
  exact mem_image.1 (h ▸ mem_range.2 hr)

include hP in
/-- Parts of consecutive ranks are adjacent intervals. -/
lemma adjacent_union {I I' : Finset ℤ} (hI : I ∈ P.parts) (hI' : I' ∈ P.parts)
    (h : sideRank P I' = sideRank P I + 1) : ∃ u v : ℤ, u ≤ v ∧ I ∪ I' = Finset.Icc u v := by
  have hbelow : ∀ x ∈ I, ∀ y ∈ I', x < y := by
    have hne : I ≠ I' := fun e => by
      rw [e] at h
      omega
    rcases part_tri P hP hI hI' hne with h1 | h1
    · exact h1
    · have := sideRank_lt_of_below P hI' h1
      omega
  have hsI := P.le hI
  have hsI' := P.le hI'
  obtain ⟨u, v, huv, hIe⟩ := part_form P hP hI
  obtain ⟨u', v', huv', hIe'⟩ := part_form P hP hI'
  have hvu : v < u' := hbelow v (hIe ▸ right_mem_Icc.2 huv) u' (hIe' ▸ left_mem_Icc.2 huv')
  have hadj : u' = v + 1 := by
    by_contra hc
    have h1 : u ∈ Finset.Icc lo hi := hsI (hIe ▸ left_mem_Icc.2 huv)
    have h2 : u' ∈ Finset.Icc lo hi := hsI' (hIe' ▸ left_mem_Icc.2 huv')
    rw [mem_Icc] at h1 h2
    have hz : v + 1 ∈ Finset.Icc lo hi := mem_Icc.2 (by omega)
    obtain ⟨J, hJ, hzJ⟩ := P.exists_mem hz
    have hzI : v + 1 ∉ I := by
      rw [hIe, mem_Icc]
      omega
    have hzI' : v + 1 ∉ I' := by
      rw [hIe', mem_Icc]
      omega
    have hJI : I ≠ J := fun e => hzI (e ▸ hzJ)
    have hJI' : J ≠ I' := fun e => hzI' (e ▸ hzJ)
    have l1 : sideRank P I < sideRank P J := by
      rcases part_tri P hP hI hJ hJI with g | g
      · exact sideRank_lt_of_below P hI g
      · have := g (v + 1) hzJ v (hIe ▸ right_mem_Icc.2 huv)
        omega
    have l2 : sideRank P J < sideRank P I' := by
      rcases part_tri P hP hJ hI' hJI' with g | g
      · exact sideRank_lt_of_below P hJ g
      · have := g u' (hIe' ▸ left_mem_Icc.2 huv') (v + 1) hzJ
        omega
    omega
  refine ⟨u, v', by omega, ?_⟩
  rw [hIe, hIe']
  ext x
  simp only [mem_union, mem_Icc]
  omega

end Side

/-! ### The coordinate path -/

/-- The number of steps of the path to the offset `k`. -/
def plen (k : Fin 3 → ℤ) : ℕ :=
  (k 0).natAbs + (k 1).natAbs + (k 2).natAbs

/-- The number of steps made before the direction `i`. -/
def pbefore (k : Fin 3 → ℤ) (i : Fin 3) : ℕ :=
  if i = 0 then 0 else if i = 1 then (k 0).natAbs else (k 0).natAbs + (k 1).natAbs

/-- The position after `s` steps: first along the first direction, then along the second, then along the third. -/
def pstep (k : Fin 3 → ℤ) (s : ℕ) : Fin 3 → ℤ :=
  fun i => if 0 ≤ k i then min (max ((s : ℤ) - pbefore k i) 0) (k i) else max (-max ((s : ℤ) - pbefore k i) 0) (k i)

lemma pbefore_vals (k : Fin 3 → ℤ) :
    pbefore k 0 = 0 ∧ pbefore k 1 = (k 0).natAbs ∧ pbefore k 2 = (k 0).natAbs + (k 1).natAbs :=
  ⟨rfl, rfl, rfl⟩

lemma pstep_zero (k : Fin 3 → ℤ) : pstep k 0 = 0 := by
  funext i
  simp only [pstep, Pi.zero_apply]
  split_ifs <;> omega

lemma pstep_end (k : Fin 3 → ℤ) : pstep k (plen k) = k := by
  obtain ⟨h0, h1, h2⟩ := pbefore_vals k
  have h : ∀ i, pbefore k i + (k i).natAbs ≤ plen k := by
    intro i
    unfold plen
    fin_cases i
    · change pbefore k 0 + (k 0).natAbs ≤ _
      omega
    · change pbefore k 1 + (k 1).natAbs ≤ _
      omega
    · change pbefore k 2 + (k 2).natAbs ≤ _
      omega
  funext i
  have := h i
  unfold pstep
  split_ifs <;> omega

lemma pstep_between (k : Fin 3 → ℤ) (s : ℕ) (i : Fin 3) :
    min 0 (k i) ≤ pstep k s i ∧ pstep k s i ≤ max 0 (k i) := by
  unfold pstep
  split_ifs <;> omega

lemma pstep_succ (k : Fin 3 → ℤ) {s : ℕ} (hs : s < plen k) :
    ∃ j : Fin 3, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ i, pstep k (s + 1) i = pstep k s i + if i = j then σ else 0 := by
  unfold plen at hs
  obtain ⟨b0, b1, b2⟩ := pbefore_vals k
  have key : ∀ j : Fin 3, pbefore k j ≤ s → s < pbefore k j + (k j).natAbs →
      (∀ i, i < j → pbefore k i + (k i).natAbs ≤ pbefore k j) →
      (∀ i, j < i → pbefore k j + (k j).natAbs ≤ pbefore k i) →
      ∃ j : Fin 3, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ i, pstep k (s + 1) i = pstep k s i + if i = j then σ else 0 := by
    intro j h1 h2 hlo hhi
    refine ⟨j, if 0 ≤ k j then 1 else -1, by split_ifs <;> simp, fun i => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · have := hlo i h
      rw [ite_eq_right h.ne, add_zero]
      unfold pstep
      split_ifs <;> omega
    · subst h
      rw [ite_eq_left rfl]
      unfold pstep
      split_ifs <;> omega
    · have := hhi i h
      rw [ite_eq_right h.ne', add_zero]
      unfold pstep
      split_ifs <;> omega
  have f3 : ∀ p : Fin 3 → Prop, p 0 → p 1 → p 2 → ∀ i, p i := fun p h0 h1 h2 i => by
    fin_cases i
    exacts [h0, h1, h2]
  by_cases h0 : s < (k 0).natAbs
  · refine key 0 (by omega) (by omega) (f3 _ ?_ ?_ ?_) (f3 _ ?_ ?_ ?_) <;> intro h <;>
      first | exact absurd h (by decide) | omega
  · by_cases h1 : s < (k 0).natAbs + (k 1).natAbs
    · refine key 1 (by omega) (by omega) (f3 _ ?_ ?_ ?_) (f3 _ ?_ ?_ ?_) <;> intro h <;>
        first | exact absurd h (by decide) | omega
    · refine key 2 (by omega) (by omega) (f3 _ ?_ ?_ ?_) (f3 _ ?_ ?_ ?_) <;> intro h <;>
        first | exact absurd h (by decide) | omega

/-! ### The boxes -/

section Boxes

variable {J : ℝ} {a₀ : Fin 3 → ℤ} {n : ℕ} {P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))}

/-- The boxes of the product partition, as triples of sides. -/
abbrev auxBoxes (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))) : Finset (Fin 3 → Finset ℤ) :=
  Fintype.piFinset fun i => (P i).parts

/-- The rank vector of a box. -/
def brank (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))) (I : Fin 3 → Finset ℤ) : Fin 3 → ℤ :=
  fun i => (sideRank (P i) (I i) : ℤ)

lemma mem_parts {I : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P) (i : Fin 3) : I i ∈ (P i).parts :=
  Fintype.mem_piFinset.1 hI i

lemma brank_inj (hP : IsAuxSidePartitions J a₀ n P) {I I' : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P)
    (hI' : I' ∈ auxBoxes P) (h : brank P I = brank P I') : I = I' := by
  funext i
  refine sideRank_inj (P i) (fun K hK => (hP i K hK).1) (mem_parts hI i) (mem_parts hI' i) ?_
  exact Nat.cast_injective (congrFun h i)

lemma box_disjoint {I I' : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P) (hI' : I' ∈ auxBoxes P) {x : Fin 3 → ℤ}
    (hx : x ∈ productBox I) (hx' : x ∈ productBox I') : I = I' := by
  funext i
  exact (P i).eq_of_mem_parts (mem_parts hI i) (mem_parts hI' i) (Fintype.mem_piFinset.1 hx i)
    (Fintype.mem_piFinset.1 hx' i)

/-- Ranks between those of two boxes are ranks of boxes. -/
lemma box_of_between (hP : IsAuxSidePartitions J a₀ n P) {I I' : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P)
    (hI' : I' ∈ auxBoxes P) (r : Fin 3 → ℤ)
    (hr : ∀ i, min (brank P I i) (brank P I' i) ≤ r i ∧ r i ≤ max (brank P I i) (brank P I' i)) :
    ∃ K ∈ auxBoxes P, brank P K = r := by
  have h : ∀ i, ∃ K ∈ (P i).parts, sideRank (P i) K = (r i).toNat := by
    intro i
    refine sideRank_surj (P i) (fun K hK => (hP i K hK).1) ?_
    have h1 := sideRank_lt_card (P i) (mem_parts hI i)
    have h2 := sideRank_lt_card (P i) (mem_parts hI' i)
    have h3 := hr i
    unfold brank at h3
    omega
  choose K hK hKr using h
  refine ⟨K, Fintype.mem_piFinset.2 hK, funext fun i => ?_⟩
  have h3 := hr i
  unfold brank at h3 ⊢
  rw [hKr i]
  omega

lemma productBox_Icc {I : Fin 3 → Finset ℤ} {u v : Fin 3 → ℤ} (h : ∀ i, I i = Finset.Icc (u i) (v i)) :
    productBox I = box u v := by
  ext x
  simp only [productBox, Fintype.mem_piFinset, h, mem_Icc, Lib.Box.mem_box_iff]

lemma side_card {u v : ℤ} (h : u ≤ v) : (((Finset.Icc u v).card : ℕ) : ℤ) = v - u + 1 := by
  rw [Int.card_Icc]
  omega

/-- A box of the partition is a box of sites inside the cube, with sides between `J` and `2J + 2`. -/
lemma box_data (hP : IsAuxSidePartitions J a₀ n P) {I : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P) :
    ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ productBox I = box lo hi ∧ box lo hi ⊆ cube a₀ n ∧
      ∀ i, J ≤ (boxSide lo hi i : ℝ) ∧ (boxSide lo hi i : ℝ) ≤ 2 * J + 2 := by
  have h : ∀ i, ∃ u v : ℤ, u ≤ v ∧ I i = Finset.Icc u v := fun i =>
    part_form (P i) (fun K hK => (hP i K hK).1) (mem_parts hI i)
  choose u v huv hIe using h
  refine ⟨u, v, huv, productBox_Icc hIe, fun x hx => ?_, fun i => ?_⟩
  · rw [cube, Lib.Box.mem_box_iff]
    intro i
    have := (P i).le (mem_parts hI i) (hIe i ▸ mem_Icc.2 ((Lib.Box.mem_box_iff _ _ _).1 hx i))
    exact mem_Icc.1 this
  · have hc : (boxSide u v i : ℝ) = ((I i).card : ℝ) := by
      have h1 : boxSide u v i = ((I i).card : ℤ) := by
        rw [hIe i, side_card (huv i), boxSide]
      rw [h1, Int.cast_natCast]
    rw [hc]
    exact (hP i (I i) (mem_parts hI i)).2

lemma box_card_ge (hP : IsAuxSidePartitions J a₀ n P) (hJ : 0 ≤ J) {I : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P) :
    J ^ 3 ≤ ((productBox I).card : ℝ) := by
  rw [productBox, Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_three, pow_three']
  have h : ∀ i, J ≤ ((I i).card : ℝ) := fun i => (hP i (I i) (mem_parts hI i)).2.1
  exact mul_le_mul (mul_le_mul (h 0) (h 1) hJ (Nat.cast_nonneg _)) (h 2) hJ
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Two adjacent boxes lie in a box inside the cube with sides at most `4J + 4`. -/
lemma adjacent_box (hP : IsAuxSidePartitions J a₀ n P) {I I' : Fin 3 → Finset ℤ} (hI : I ∈ auxBoxes P)
    (hI' : I' ∈ auxBoxes P) (j : Fin 3) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ i, brank P I' i = brank P I i + if i = j then σ else 0) :
    ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ box lo hi ⊆ cube a₀ n ∧ productBox I ⊆ box lo hi ∧ productBox I' ⊆ box lo hi ∧
      (∀ i, (boxSide lo hi i : ℝ) ≤ 4 * J + 4) ∧ ∀ x ∈ box lo hi, x ∈ productBox I ∨ x ∈ productBox I' := by
  have hsame : ∀ i, i ≠ j → I' i = I i := fun i hi => by
    have h := hr i
    rw [ite_eq_right hi, add_zero] at h
    exact sideRank_inj (P i) (fun K hK => (hP i K hK).1) (mem_parts hI' i) (mem_parts hI i) (Nat.cast_injective h)
  have hunion : ∃ u v : ℤ, u ≤ v ∧ I j ∪ I' j = Finset.Icc u v := by
    have h := hr j
    rw [ite_eq_left rfl] at h
    unfold brank at h
    rcases hσ with rfl | rfl
    · exact adjacent_union (P j) (fun K hK => (hP j K hK).1) (mem_parts hI j) (mem_parts hI' j) (by omega)
    · rw [union_comm]
      exact adjacent_union (P j) (fun K hK => (hP j K hK).1) (mem_parts hI' j) (mem_parts hI j) (by omega)
  have h : ∀ i, ∃ u v : ℤ, u ≤ v ∧ I i ∪ I' i = Finset.Icc u v := by
    intro i
    by_cases hi : i = j
    · rw [hi]
      exact hunion
    · rw [hsame i hi, union_self]
      exact part_form (P i) (fun K hK => (hP i K hK).1) (mem_parts hI i)
  choose u v huv hU using h
  have hmem : ∀ x, x ∈ box u v ↔ ∀ i, x i ∈ I i ∪ I' i := fun x => by
    rw [Lib.Box.mem_box_iff]
    exact forall_congr' fun i => by rw [hU i, mem_Icc]
  refine ⟨u, v, huv, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun i => ?_, fun x hx => ?_⟩
  · rw [cube, Lib.Box.mem_box_iff]
    intro i
    rcases mem_union.1 ((hmem x).1 hx i) with h | h
    · exact mem_Icc.1 ((P i).le (mem_parts hI i) h)
    · exact mem_Icc.1 ((P i).le (mem_parts hI' i) h)
  · exact (hmem x).2 fun i => mem_union_left _ (Fintype.mem_piFinset.1 hx i)
  · exact (hmem x).2 fun i => mem_union_right _ (Fintype.mem_piFinset.1 hx i)
  · have h1 : boxSide u v i = ((I i ∪ I' i).card : ℤ) := by
      rw [hU i, side_card (huv i), boxSide]
    have h2 : (((I i ∪ I' i).card : ℕ) : ℝ) ≤ ((I i).card : ℝ) + ((I' i).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    have h3 := (hP i (I i) (mem_parts hI i)).2.2
    have h4 := (hP i (I' i) (mem_parts hI' i)).2.2
    rw [h1, Int.cast_natCast]
    linarith
  · by_cases hj : x j ∈ I j
    · left
      refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hi : i = j
      · rw [hi]
        exact hj
      · have := (hmem x).1 hx i
        rwa [hsame i hi, union_self] at this
    · right
      refine Fintype.mem_piFinset.2 fun i => ?_
      by_cases hi : i = j
      · rw [hi]
        exact (mem_union.1 ((hmem x).1 hx j)).resolve_left hj
      · have := (hmem x).1 hx i
        rw [hsame i hi]
        rwa [hsame i hi, union_self] at this

end Boxes

end QD.Lib.AltSlopes
