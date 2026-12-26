module

public import QD.Lib.LevelGrid
public import QD.Defs.M1.Walk
public import QD.Lib.M9FullCore.Loc

/-!
# Lemma 14.20: grids on the subcubes compatible with `𝒢`

  applies Lemma 14.16 on each subcube `Λₓ` with a grid of level `ℓ_J`; the comparisons of
step 3 need its cells near the centre to be those of `𝒢`. On each side `[b + 1, b + m]` of the subcube we keep the
intervals of the side partition of `𝒢` between the end of the interval of `b + 3ℓ + 1` and the start of the interval of
`b + m - 3ℓ`, and cut the two remaining end segments (of `3ℓ + 1` to `6ℓ + 1` sites) into blocks (`QD.Lib.LevelGrid`).
-/

@[expose] public section

namespace QD.Lib.M9FullCore

open QD.Lib.LevelGrid

/-- The cells of a side partition of a grid: intervals of `ℓ` to `3ℓ` sites. -/
def GoodSide (ℓ : ℕ) {s : Finset ℤ} (P : Finpartition s) : Prop :=
  ∀ I ∈ P.parts, (∃ u v : ℤ, I = Finset.Icc u v) ∧ ℓ ≤ I.card ∧ I.card ≤ 3 * ℓ

lemma goodSide_sidePartition (l : ℤ) {n ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) : GoodSide ℓ (sidePartition l n ℓ hℓ hn) := by
  intro I hI
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hI
  have h := card_block (l := l) (n := n) (t := t) hℓ
  exact ⟨⟨_, _, rfl⟩, h.1, by omega⟩

/-- The product partition of a box from partitions of its sides, with the part of each site. -/
lemma exists_prod_partition (lo hi : Fin 3 → ℤ) (P : (i : Fin 3) → Finpartition (Finset.Icc (lo i) (hi i))) :
    ∃ Pt : Finpartition (box lo hi), Pt.parts = (Fintype.piFinset fun i => (P i).parts).image Fintype.piFinset ∧
      ∀ y ∈ box lo hi, Pt.part y = Fintype.piFinset fun i => (P i).part (y i) := by
  have hmem : ∀ y ∈ box lo hi, ∀ i, y i ∈ Finset.Icc (lo i) (hi i) := fun y hy i => by
    have h := Finset.mem_Icc.1 hy
    exact Finset.mem_Icc.2 ⟨h.1 i, h.2 i⟩
  set parts := (Fintype.piFinset fun i => (P i).parts).image Fintype.piFinset with hparts
  have hsub : ∀ Q ∈ parts, Q ⊆ box lo hi := by
    intro Q hQ x hx
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
    have h : ∀ i, x i ∈ Finset.Icc (lo i) (hi i) := fun i =>
      (P i).le (Fintype.mem_piFinset.1 hI i) (Fintype.mem_piFinset.1 hx i)
    exact Finset.mem_Icc.2 ⟨fun i => (Finset.mem_Icc.1 (h i)).1, fun i => (Finset.mem_Icc.1 (h i)).2⟩
  have hcell : ∀ y ∈ box lo hi, (Fintype.piFinset fun i => (P i).part (y i)) ∈ parts ∧
      y ∈ Fintype.piFinset fun i => (P i).part (y i) := fun y hy =>
    ⟨Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => (P i).part_mem.2 (hmem y hy i)),
      Fintype.mem_piFinset.2 fun i => (P i).mem_part (hmem y hy i)⟩
  have huniq : ∀ y ∈ box lo hi, ∀ Q, Q ∈ parts ∧ y ∈ Q → Q = Fintype.piFinset fun i => (P i).part (y i) := by
    intro y hy Q hQ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ.1
    refine congrArg _ (funext fun i => ?_)
    exact (P i).eq_of_mem_parts (Fintype.mem_piFinset.1 hI i) ((P i).part_mem.2 (hmem y hy i))
      (Fintype.mem_piFinset.1 hQ.2 i) ((P i).mem_part (hmem y hy i))
  have hne : ∅ ∉ parts := by
    intro h
    obtain ⟨I, hI, h0⟩ := Finset.mem_image.1 h
    exact (Fintype.piFinset_nonempty.2 fun i => (P i).nonempty_of_mem_parts (Fintype.mem_piFinset.1 hI i)).ne_empty h0
  set Pt := Finpartition.ofExistsUnique parts hsub (fun y hy => ⟨_, hcell y hy, huniq y hy⟩) hne
  refine ⟨Pt, rfl, fun y hy => ?_⟩
  exact Pt.eq_of_mem_parts (Pt.part_mem.2 hy) (hcell y hy).1 (Pt.mem_part hy) (hcell y hy).2

/-- A grid from side partitions, with the cell of each site. -/
lemma exists_grid_of_sides (b : Fin 3 → ℤ) (m ℓ : ℕ) (P : (i : Fin 3) → Finpartition (Finset.Icc (b i + 1) (b i + m)))
    (hP : ∀ i, GoodSide ℓ (P i)) :
    ∃ 𝒢 : Finpartition (cube b m), IsGridOfLevel ℓ (cube b m) 𝒢 ∧
      ∀ y ∈ cube b m, 𝒢.part y = Fintype.piFinset fun i => (P i).part (y i) := by
  obtain ⟨𝒢, hparts, hpart⟩ := exists_prod_partition (fun i => b i + 1) (fun i => b i + m) P
  exact ⟨𝒢, ⟨b, m, rfl, P, hP, hparts⟩, hpart⟩

/-! ### One side -/

section Side

variable {a b : ℤ} {n m ℓ : ℕ} {P : Finpartition (Finset.Icc (a + 1) (a + n))}

lemma exists_Icc_of_goodSide (hP : GoodSide ℓ P) {x : ℤ} (hx : x ∈ Finset.Icc (a + 1) (a + n)) :
    ∃ u v : ℤ, P.part x = Finset.Icc u v ∧ u ≤ x ∧ x ≤ v ∧ v + 1 - u ≤ 3 * ℓ := by
  obtain ⟨⟨u, v, huv⟩, -, h3⟩ := hP _ (P.part_mem.2 hx)
  have hxI := P.mem_part hx
  rw [huv] at hxI h3
  rw [Int.card_Icc] at h3
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hxI
  exact ⟨u, v, huv, h1, h2, by omega⟩

/-- The parts of `P` inside `[u, v]` cover `[u, v]` when `u - 1` and `v + 1` end and start parts. -/
lemma part_subset_of_ends (hP : GoodSide ℓ P) {u v x : ℤ} (hx : x ∈ Finset.Icc u v)
    (hxs : x ∈ Finset.Icc (a + 1) (a + n))
    (hu : u - 1 ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part (u - 1), w ≤ u - 1)
    (hv : v + 1 ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part (v + 1), v + 1 ≤ w) :
    P.part x ⊆ Finset.Icc u v := by
  obtain ⟨p, q, hpq, hpx, hxq, -⟩ := exists_Icc_of_goodSide hP hxs
  obtain ⟨hux, hxv⟩ := Finset.mem_Icc.1 hx
  rw [hpq]
  refine Finset.Icc_subset_Icc ?_ ?_
  · by_contra hlt
    push Not at hlt
    have hmem : u - 1 ∈ Finset.Icc (a + 1) (a + n) := by
      have := (P.le (P.part_mem.2 hxs)) (show u - 1 ∈ P.part x by rw [hpq]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      exact this
    have heq : P.part (u - 1) = P.part x :=
      P.eq_of_mem_parts (P.part_mem.2 hmem) (P.part_mem.2 hxs) (P.mem_part hmem)
        (by rw [hpq]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have := hu hmem x (heq ▸ P.mem_part hxs)
    omega
  · by_contra hlt
    push Not at hlt
    have hmem : v + 1 ∈ Finset.Icc (a + 1) (a + n) :=
      (P.le (P.part_mem.2 hxs)) (show v + 1 ∈ P.part x by rw [hpq]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have heq : P.part (v + 1) = P.part x :=
      P.eq_of_mem_parts (P.part_mem.2 hmem) (P.part_mem.2 hxs) (P.mem_part hmem)
        (by rw [hpq]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have := hv hmem x (heq ▸ P.mem_part hxs)
    omega

end Side

/-! ### The subcube grid -/

lemma part_eq_of_grid {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {a : Fin 3 → ℤ} {n : ℕ} (hΛ : Λ = cube a n)
    {P : (i : Fin 3) → Finpartition (Finset.Icc (a i + 1) (a i + n))}
    (hparts : 𝒢.parts = (Fintype.piFinset fun i => (P i).parts).image Fintype.piFinset) {y : Fin 3 → ℤ} (hy : y ∈ Λ) :
    𝒢.part y = Fintype.piFinset fun i => (P i).part (y i) := by
  have hmem : ∀ i, y i ∈ Finset.Icc (a i + 1) (a i + n) := fun i => by
    rw [hΛ] at hy
    have h := Finset.mem_Icc.1 hy
    exact Finset.mem_Icc.2 ⟨h.1 i, h.2 i⟩
  refine 𝒢.eq_of_mem_parts (𝒢.part_mem.2 hy) ?_ (𝒢.mem_part hy) (Fintype.mem_piFinset.2 fun i => (P i).mem_part (hmem i))
  rw [hparts]
  exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => (P i).part_mem.2 (hmem i))

/-- The cell averages agree on the rows of the sites whose cells agree. -/
lemma cellAverage_row_eq {Λ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) (𝒢 : Finpartition Λ) (𝒢' : Finpartition Λ₂) (y w : Λ)
    (hy : y.1 ∈ Λ₂) (hpart : 𝒢'.part y.1 = 𝒢.part y.1) :
    cellAverage 𝒢 y w = ext h (cellAverage 𝒢') y w := by
  rw [ext_apply, dite_eq_left hy]
  have hyc : y.1 ∈ 𝒢.part y.1 := 𝒢.mem_part y.2
  by_cases hw : w.1 ∈ Λ₂
  · rw [dite_eq_left hw]
    simp only [cellAverage]
    rw [hpart]
    by_cases hc : 𝒢.part y.1 = 𝒢.part w.1
    · have hw' : w.1 ∈ 𝒢.part y.1 := hc ▸ 𝒢.mem_part w.2
      have hc' : 𝒢.part y.1 = 𝒢'.part w.1 := by
        rw [← hpart]
        exact 𝒢'.eq_of_mem_parts (𝒢'.part_mem.2 hy) (𝒢'.part_mem.2 hw) (hpart ▸ hw') (𝒢'.mem_part hw)
      rw [ite_eq_left hc, ite_eq_left hc']
    · have hc' : ¬ 𝒢.part y.1 = 𝒢'.part w.1 := by
        intro hc'
        refine hc ?_
        have hw' : w.1 ∈ 𝒢.part y.1 := hc' ▸ 𝒢'.mem_part hw
        exact 𝒢.eq_of_mem_parts (𝒢.part_mem.2 y.2) (𝒢.part_mem.2 w.2) hw' (𝒢.mem_part w.2)
      rw [ite_eq_right hc, ite_eq_right hc']
  · rw [dite_eq_right hw]
    simp only [cellAverage]
    refine ite_eq_right fun hc => absurd ?_ hw
    have hw' : w.1 ∈ 𝒢.part y.1 := hc ▸ 𝒢.mem_part w.2
    rw [← hpart] at hw'
    exact (𝒢'.le (𝒢'.part_mem.2 hy)) hw'

end QD.Lib.M9FullCore
