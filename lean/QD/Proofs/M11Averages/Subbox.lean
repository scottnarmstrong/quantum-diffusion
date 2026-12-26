module

public import QD.Lib.LevelGrid
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Lemma 16.10: subboxes of a cell in eight parity classes

"Divide a partition cell into subboxes `Q'` … Group the subboxes according to the parities of their three indices. In each of
the eight classes, distinct subboxes are separated in one coordinate by a full subbox." Each side of the box `[lo, hi]` is cut
into blocks of `ℓ` sites, the last one taking the remainder (`QD.Lib.LevelGrid.block`); the subbox of index `t` is the product
of the blocks `t i`.
-/

@[expose] public section

namespace QD.M11Averages

open QD.Lib QD.Lib.LevelGrid

/-- The number of sites of the side `i` of `[lo, hi]`. -/
def sideLen (lo hi : Site) (i : Fin 3) : ℕ := (hi i - lo i + 1).toNat

/-- The lower corner of the subbox of index `t`. -/
def bLo (lo : Site) (ℓ : ℕ) (t : Fin 3 → ℕ) : Site := fun i => lo i - 1 + 1 + ((t i * ℓ : ℕ) : ℤ)

/-- The upper corner of the subbox of index `t`. -/
def bHi (lo hi : Site) (ℓ : ℕ) (t : Fin 3 → ℕ) : Site := fun i =>
  if t i + 1 = sideLen lo hi i / ℓ then lo i - 1 + (sideLen lo hi i : ℤ) else lo i - 1 + (((t i + 1) * ℓ : ℕ) : ℤ)

/-- The subbox of index `t`. -/
def sub (lo hi : Site) (ℓ : ℕ) (t : Fin 3 → ℕ) : Finset Site := box (bLo lo ℓ t) (bHi lo hi ℓ t)

/-- The indices of the subboxes. -/
def idx (lo hi : Site) (ℓ : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun i => Finset.range (sideLen lo hi i / ℓ)

variable {lo hi : Site} {ℓ : ℕ}

lemma block_eq (lo hi : Site) (ℓ : ℕ) (t : Fin 3 → ℕ) (i : Fin 3) :
    LevelGrid.block (lo i - 1) (sideLen lo hi i) ℓ (t i) = Finset.Icc (bLo lo ℓ t i) (bHi lo hi ℓ t i) := rfl

lemma mem_box_iff {a b x : Site} : x ∈ box a b ↔ ∀ i, x i ∈ Finset.Icc (a i) (b i) := by
  simp only [box, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma mem_sub {t : Fin 3 → ℕ} {x : Site} : x ∈ sub lo hi ℓ t ↔ ∀ i, x i ∈ LevelGrid.block (lo i - 1) (sideLen lo hi i) ℓ (t i) := by
  rw [sub, mem_box_iff]
  rfl

lemma icc_eq (lo hi : Site) (i : Fin 3) (hle : lo i ≤ hi i) :
    Finset.Icc (lo i) (hi i) = Finset.Icc (lo i - 1 + 1) (lo i - 1 + (sideLen lo hi i : ℤ)) := by
  have h : ((sideLen lo hi i : ℕ) : ℤ) = hi i - lo i + 1 := by
    rw [sideLen]
    omega
  rw [h]
  congr 1 <;> ring

/-- The subboxes cover the box. -/
lemma box_eq_biUnion (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i) :
    box lo hi = (idx lo hi ℓ).biUnion (sub lo hi ℓ) := by
  ext x
  rw [Finset.mem_biUnion, mem_box_iff]
  constructor
  · intro hx
    have h : ∀ i, ∃ t < sideLen lo hi i / ℓ, x i ∈ LevelGrid.block (lo i - 1) (sideLen lo hi i) ℓ t := fun i => by
      refine exists_mem_block hℓ (hside i) ?_
      rw [← icc_eq lo hi i (hle i)]
      exact hx i
    choose t ht hxt using h
    exact ⟨t, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (ht i), mem_sub.2 hxt⟩
  · rintro ⟨t, ht, hx⟩ i
    rw [icc_eq lo hi i (hle i)]
    exact block_subset (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i)) (mem_sub.1 hx i)

lemma mem_idx {t : Fin 3 → ℕ} : t ∈ idx lo hi ℓ ↔ ∀ i, t i < sideLen lo hi i / ℓ := by
  simp only [idx, Fintype.mem_piFinset, Finset.mem_range]

/-- The subboxes are disjoint. -/
lemma pairwiseDisjoint_sub : (idx lo hi ℓ : Set (Fin 3 → ℕ)).PairwiseDisjoint (sub lo hi ℓ) := by
  intro s hs t ht hst
  have hs' := mem_idx.1 (Finset.mem_coe.1 hs)
  have ht' := mem_idx.1 (Finset.mem_coe.1 ht)
  obtain ⟨i, hne⟩ : ∃ i, s i ≠ t i := by
    by_contra h
    push Not at h
    exact hst (funext h)
  refine Finset.disjoint_left.2 fun x hx hy => ?_
  have hx' := mem_sub.1 hx i
  have hy' := mem_sub.1 hy i
  rcases lt_or_gt_of_ne hne with h | h
  · exact Finset.disjoint_left.1 (disjoint_block h (ht' i)) hx' hy'
  · exact Finset.disjoint_left.1 (disjoint_block h (hs' i)) hy' hx'

lemma sum_box_eq {β : Type*} [AddCommMonoid β] (hle : lo ≤ hi) (hℓ : 0 < ℓ) (hside : ∀ i, ℓ ≤ sideLen lo hi i)
    (f : Site → β) : ∑ x ∈ box lo hi, f x = ∑ t ∈ idx lo hi ℓ, ∑ x ∈ sub lo hi ℓ t, f x := by
  rw [box_eq_biUnion hle hℓ hside, Finset.sum_biUnion pairwiseDisjoint_sub]

lemma card_box_eq (a b : Site) : (box a b).card = ∏ i, (b i + 1 - a i).toNat := by
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc]

lemma card_sub_eq (t : Fin 3 → ℕ) : (sub lo hi ℓ t).card = ∏ i, (LevelGrid.block (lo i - 1) (sideLen lo hi i) ℓ (t i)).card := by
  rw [sub, card_box_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [block_eq, Int.card_Icc]

lemma card_box_lohi : (box lo hi).card = ∏ i, sideLen lo hi i := by
  rw [card_box_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sideLen]
  congr 1
  ring

/-- A subbox has fewer than `2ℓ` sites on each side. -/
lemma card_sub_le (hℓ : 0 < ℓ) (t : Fin 3 → ℕ) : (sub lo hi ℓ t).card ≤ (2 * ℓ) ^ 3 := by
  rw [card_sub_eq, Fin.prod_univ_three, pow_three']
  have h : ∀ i, (LevelGrid.block (lo i - 1) (sideLen lo hi i) ℓ (t i)).card ≤ 2 * ℓ := fun i => by
    have := (card_block (l := lo i - 1) (n := sideLen lo hi i) (t := t i) hℓ).2
    omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)

lemma card_sub_pos (hℓ : 0 < ℓ) (t : Fin 3 → ℕ) : 0 < (sub lo hi ℓ t).card := by
  rw [card_sub_eq]
  refine Finset.prod_pos fun i _ => ?_
  have := (card_block (l := lo i - 1) (n := sideLen lo hi i) (t := t i) hℓ).1
  omega

/-- A subbox is a box with sides at least `ℓ`. -/
lemma sub_isBox (hℓ : 0 < ℓ) (t : Fin 3 → ℕ) : IsBoxWithSidesAtLeast (ℓ : ℝ) (sub lo hi ℓ t) := by
  have h : ∀ i, (ℓ : ℤ) ≤ bHi lo hi ℓ t i - bLo lo ℓ t i + 1 := fun i => by
    have := (card_block (l := lo i - 1) (n := sideLen lo hi i) (t := t i) hℓ).1
    rw [block_eq, Int.card_Icc] at this
    omega
  refine ⟨bLo lo ℓ t, bHi lo hi ℓ t, fun i => ?_, rfl, fun i => ?_⟩
  · change bLo lo ℓ t i ≤ bHi lo hi ℓ t i
    have := h i
    omega
  · have h' : (ℓ : ℤ) ≤ boxSide (bLo lo ℓ t) (bHi lo hi ℓ t) i := h i
    exact_mod_cast h'

lemma block_sep {l : ℤ} {n m s t : ℕ} (hst : s + 2 ≤ t) (ht : t < n / m) {x y : ℤ} (hx : x ∈ LevelGrid.block l n m s)
    (hy : y ∈ LevelGrid.block l n m t) : (m : ℤ) + 1 ≤ y - x := by
  have hle : (s + 2) * m ≤ t * m := Nat.mul_le_mul_right m hst
  have e : (s + 2) * m = (s + 1) * m + m := Nat.succ_mul (s + 1) m
  rw [LevelGrid.block, Finset.mem_Icc, ite_eq_right (by omega : s + 1 ≠ n / m)] at hx
  rw [LevelGrid.block, Finset.mem_Icc] at hy
  omega

/-- **Separation in a parity class.** -/
lemma sub_sep {s t : Fin 3 → ℕ} (hs : s ∈ idx lo hi ℓ) (ht : t ∈ idx lo hi ℓ)
    (hpar : (fun i => s i % 2) = fun i => t i % 2) (hst : s ≠ t) :
    ∃ i, ∀ x ∈ sub lo hi ℓ s, ∀ y ∈ sub lo hi ℓ t, (ℓ : ℝ) + 1 ≤ |((x i - y i : ℤ) : ℝ)| := by
  obtain ⟨i, hne⟩ : ∃ i, s i ≠ t i := by
    by_contra h
    push Not at h
    exact hst (funext h)
  have hp : s i % 2 = t i % 2 := congrFun hpar i
  refine ⟨i, fun x hx y hy => ?_⟩
  have hx' := mem_sub.1 hx i
  have hy' := mem_sub.1 hy i
  have key : (ℓ : ℤ) + 1 ≤ |x i - y i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := block_sep (by omega : s i + 2 ≤ t i) (mem_idx.1 ht i) hx' hy'
      rw [abs_sub_comm]
      exact this.trans (le_abs_self _)
    · have := block_sep (by omega : t i + 2 ≤ s i) (mem_idx.1 hs i) hy' hx'
      exact this.trans (le_abs_self _)
  exact_mod_cast key

end QD.M11Averages
