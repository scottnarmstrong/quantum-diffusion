module

public import QD.Defs.Setting.Lengths
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Library: a grid of level `ℓ` on every cube of side at least `ℓ`

Each side is cut into `n / ℓ` consecutive intervals of `ℓ` sites, the last of which also takes the remainder. The side partition
is moved from `QD.Proofs.ExistAuxPartitions`.
-/

@[expose] public section

namespace QD.Lib.LevelGrid

/-- The `t`-th block when `(l, l + n]` is cut into `n / m` blocks of `m` sites, the last one taking the remainder. -/
def block (l : ℤ) (n m t : ℕ) : Finset ℤ :=
  Finset.Icc (l + 1 + (t * m : ℕ)) (if t + 1 = n / m then l + n else l + ((t + 1) * m : ℕ))

lemma card_block {l : ℤ} {n m t : ℕ} (hm : 0 < m) :
    m ≤ (block l n m t).card ∧ (block l n m t).card + 1 ≤ 2 * m := by
  have hmul : (t + 1) * m = t * m + m := Nat.succ_mul t m
  rw [block, Int.card_Icc]
  split_ifs with h
  · have hdiv := Nat.div_add_mod n m
    have hmod := Nat.mod_lt n hm
    rw [← h, mul_comm, hmul] at hdiv
    omega
  · omega

lemma block_subset {l : ℤ} {n m t : ℕ} (ht : t < n / m) : block l n m t ⊆ Finset.Icc (l + 1) (l + n) := by
  have hle : (t + 1) * m ≤ n := (Nat.mul_le_mul_right m ht).trans (Nat.div_mul_le_self n m)
  refine Finset.Icc_subset_Icc (by omega) ?_
  split_ifs <;> omega

lemma disjoint_block {l : ℤ} {n m s t : ℕ} (hst : s < t) (ht : t < n / m) :
    Disjoint (block l n m s) (block l n m t) := by
  have hle : (s + 1) * m ≤ t * m := Nat.mul_le_mul_right m hst
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  rw [block, Finset.mem_Icc, ite_eq_right (by omega : s + 1 ≠ n / m)] at hx
  rw [block, Finset.mem_Icc] at hy
  omega

lemma exists_mem_block {l x : ℤ} {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hx : x ∈ Finset.Icc (l + 1) (l + n)) :
    ∃ t < n / m, x ∈ block l n m t := by
  rw [Finset.mem_Icc] at hx
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, x = l + 1 + d := ⟨(x - l - 1).toNat, by omega⟩
  have hq : 0 < n / m := Nat.div_pos hmn hm
  have hdiv := Nat.div_add_mod d m
  have hmod := Nat.mod_lt d hm
  rw [mul_comm] at hdiv
  by_cases h : d / m + 1 < n / m
  · refine ⟨d / m, by omega, ?_⟩
    have hmul : (d / m + 1) * m = d / m * m + m := Nat.succ_mul _ m
    rw [block, Finset.mem_Icc, ite_eq_right h.ne]
    omega
  · refine ⟨n / m - 1, by omega, ?_⟩
    have hle : (n / m - 1) * m ≤ d / m * m := Nat.mul_le_mul_right m (by omega)
    rw [block, Finset.mem_Icc, ite_eq_left (by omega : n / m - 1 + 1 = n / m)]
    omega

/-- The partition of the side `(l, l + n]` into the blocks. -/
def sidePartition (l : ℤ) (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : Finpartition (Finset.Icc (l + 1) (l + n)) where
  parts := (Finset.range (n / m)).image (block l n m)
  supIndep := by
    refine Finset.supIndep_iff_pairwiseDisjoint.2 fun I hI I' hI' hne => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI')
    rcases lt_trichotomy s t with h | h | h
    · exact disjoint_block h (Finset.mem_range.1 ht)
    · exact absurd (congrArg _ h) hne
    · exact (disjoint_block h (Finset.mem_range.1 hs)).symm
  sup_parts := by
    refine le_antisymm (Finset.sup_le fun I hI => ?_) fun x hx => ?_
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hI
      exact block_subset (Finset.mem_range.1 ht)
    · obtain ⟨t, ht, hxt⟩ := exists_mem_block hm hmn hx
      exact Finset.mem_sup.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 ht), hxt⟩
  bot_notMem := by
    intro h
    obtain ⟨t, -, h0⟩ := Finset.mem_image.1 h
    have hcard := (card_block (l := l) (n := n) (t := t) hm).1
    rw [h0, Finset.bot_eq_empty, Finset.card_empty] at hcard
    omega

/-- A cube of side `n ≥ ℓ` carries a grid of level `ℓ`. -/
lemma exists_isGridOfLevel (a : Fin 3 → ℤ) {n ℓ : ℕ} (hℓ : 0 < ℓ) (hn : ℓ ≤ n) :
    ∃ 𝒢 : Finpartition (cube a n), IsGridOfLevel ℓ (cube a n) 𝒢 := by
  set P : (i : Fin 3) → Finpartition (Finset.Icc (a i + 1) (a i + n)) := fun i => sidePartition (a i) n ℓ hℓ hn with hP
  have hcell : ∀ i, ∀ I ∈ (P i).parts, (∃ u v : ℤ, I = Finset.Icc u v) ∧ ℓ ≤ I.card ∧ I.card ≤ 3 * ℓ := by
    intro i I hI
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hI
    have h := card_block (l := a i) (n := n) (t := t) hℓ
    exact ⟨⟨_, _, rfl⟩, h.1, by omega⟩
  have hsub : ∀ I ∈ Fintype.piFinset fun i => (P i).parts, Fintype.piFinset I ⊆ cube a n := by
    intro I hI x hx
    have h : ∀ i, x i ∈ Finset.Icc (a i + 1) (a i + n) := fun i =>
      (P i).le (Fintype.mem_piFinset.1 hI i) (Fintype.mem_piFinset.1 hx i)
    exact Finset.mem_Icc.2 ⟨fun i => (Finset.mem_Icc.1 (h i)).1, fun i => (Finset.mem_Icc.1 (h i)).2⟩
  refine ⟨Finpartition.ofExistsUnique ((Fintype.piFinset fun i => (P i).parts).image Fintype.piFinset) ?_ ?_ ?_,
    a, n, rfl, P, hcell, rfl⟩
  · intro Q hQ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
    exact hsub I hI
  · intro x hx
    have hx' : ∀ i, x i ∈ Finset.Icc (a i + 1) (a i + n) := fun i => by
      have h := Finset.mem_Icc.1 hx
      exact Finset.mem_Icc.2 ⟨h.1 i, h.2 i⟩
    choose I hI hxI using fun i => (P i).exists_mem (hx' i)
    refine ⟨Fintype.piFinset I, ⟨Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hI),
      Fintype.mem_piFinset.2 hxI⟩, fun Q hQ => ?_⟩
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hQ.1
    refine congrArg _ (funext fun i => ?_)
    exact (P i).eq_of_mem_parts (Fintype.mem_piFinset.1 hJ i) (hI i) (Fintype.mem_piFinset.1 hQ.2 i) (hxI i)
  · intro h
    obtain ⟨I, hI, h0⟩ := Finset.mem_image.1 h
    have hne : (Fintype.piFinset I).Nonempty :=
      Fintype.piFinset_nonempty.2 fun i => (P i).nonempty_of_mem_parts (Fintype.mem_piFinset.1 hI i)
    exact hne.ne_empty h0

end QD.Lib.LevelGrid
