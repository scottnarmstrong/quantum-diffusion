module

public import QD.Lib.CubeBlocks
public import QD.Lib.SmoothBoxes
public import QD.Lib.Walk
public import Mathlib.Order.Partition.Finpartition

/-!
# The partition of the cube into blocks of side comparable to `L`

"Partition the coordinates into boxes `Ω` of sides comparable to `J_-^{10}`" (proof of Lemma 14.12), and the bounded
overlap of the fixed enlargements of these boxes used for "Its energies sum to at most a constant by bounded overlap".
-/

@[expose] public section

namespace QD.M9Smoothing

open QD.Lib.Smooth QD.Lib.CubeBlocks

variable {a : Fin 3 → ℤ} {n L : ℕ}

lemma card_blocks_le : (blocks a n L).parts.card ≤ (cube a n).card :=
  Finpartition.card_parts_le_card _

/-- A point of a block, used as the center of its enlargements. -/
noncomputable def center (Q : Finset (Fin 3 → ℤ)) : Fin 3 → ℤ :=
  if h : Q.Nonempty then h.choose else 0

lemma center_mem {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ (blocks a n L).parts) : center Q ∈ Q := by
  have h := (blocks a n L).nonempty_of_mem_parts hQ
  rw [center, dite_eq_left h]
  exact h.choose_spec

lemma supDist_center_le (hL : 0 < L) (hn : L ≤ n) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ (blocks a n L).parts)
    {z : Fin 3 → ℤ} (hz : z ∈ Q) : supDist (center Q) z ≤ 2 * L := by
  have hc := center_mem hQ
  obtain ⟨y, -, rfl⟩ := mem_blocks.1 hQ
  rw [block3, Finset.mem_filter] at hc hz
  exact supDist_le_of_block hL hn hc.1 hz.1 (hc.2.trans hz.2.symm)

/-- Bounded overlap: a site is within `6L` of the centers of at most `15³` blocks. -/
lemma card_overlap_le (hL : 0 < L) (hn : L ≤ n) {y : Fin 3 → ℤ} (hy : y ∈ cube a n) :
    ((blocks a n L).parts.filter fun Q => supDist (center Q) y ≤ 6 * L).card ≤ 15 ^ 3 := by
  set k := blockIndex a n L y with hk
  set f : Finset (Fin 3 → ℤ) → (Fin 3 → ℕ) := fun Q => blockIndex a n L (center Q) with hf
  set T : Finset (Fin 3 → ℕ) := Fintype.piFinset fun i => Finset.Icc (k i - 7) (k i + 7) with hT
  have hcard : T.card ≤ 15 ^ 3 := by
    rw [hT, Fintype.card_piFinset, show (15 : ℕ) ^ 3 = ∏ _i : Fin 3, 15 by simp]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [Nat.card_Icc]
    omega
  have hfe : ∀ Q ∈ (blocks a n L).parts, Q = block3 a n L (f Q) := by
    intro Q hQ
    have hc := center_mem hQ
    obtain ⟨z, -, rfl⟩ := mem_blocks.1 hQ
    have e : blockIndex a n L (center (block3 a n L (blockIndex a n L z))) = blockIndex a n L z :=
      (Finset.mem_filter.1 hc).2
    simp only [hf]
    rw [e]
  refine le_trans (Finset.card_le_card_of_injOn f (fun Q hQ => ?_) fun Q hQ Q' hQ' h => ?_) hcard
  · rw [Finset.coe_filter] at hQ
    obtain ⟨hQp, hQy⟩ := hQ
    have hc : center Q ∈ cube a n := (blocks a n L).le hQp (center_mem hQp)
    rw [hT, Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have h1 := index_bounds hL hn hc i
    have h2 := index_bounds hL hn hy i
    have hd : (center Q i - y i).natAbs ≤ 6 * L :=
      (Finset.le_sup (f := fun i => (center Q i - y i).natAbs) (Finset.mem_univ i)).trans hQy
    rw [← hk] at h2
    have h1' := h1.1
    have h13 := h1.2.2
    have h2' := h2.1
    have h23 := h2.2.2
    rw [Finset.mem_Icc]
    change k i - 7 ≤ blockIndex a n L (center Q) i ∧ blockIndex a n L (center Q) i ≤ k i + 7
    set p := blockIndex a n L (center Q) i
    have hlt1 : k i * L < (p + 8) * L := by
      have e : (p + 8) * L = p * L + 8 * L := by ring
      omega
    have hlt2 : p * L < (k i + 8) * L := by
      have e : (k i + 8) * L = k i * L + 8 * L := by ring
      omega
    have h3 := Nat.lt_of_mul_lt_mul_right hlt1
    have h4 := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  · rw [Finset.coe_filter] at hQ hQ'
    rw [hfe Q hQ.1, hfe Q' hQ'.1, h]

end QD.M9Smoothing
