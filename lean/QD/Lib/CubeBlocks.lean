module

public import QD.Lib.SmoothBoxes
public import Mathlib.Order.Partition.Finpartition

/-!
# Library: the partition of a cube into blocks of side comparable to `L`

The boxes of sides comparable to `L` into which a cube is cut (proof of Lemma 14.12).
-/

@[expose] public section

namespace QD.Lib.CubeBlocks

open QD.Lib.Smooth

variable (a : Fin 3 → ℤ) (n L : ℕ)

/-- The index of the block of a site: the last block in each direction takes the remainder. -/
def blockIndex (y : Fin 3 → ℤ) : Fin 3 → ℕ :=
  fun i => min ((y i - a i - 1).toNat / L) (n / L - 1)

/-- The block with the index `k`. -/
def block3 (k : Fin 3 → ℕ) : Finset (Fin 3 → ℤ) :=
  (cube a n).filter fun y => blockIndex a n L y = k

/-- The blocks of the cube. -/
def blocks : Finpartition (cube a n) :=
  Finpartition.ofExistsUnique ((cube a n).image fun y => block3 a n L (blockIndex a n L y))
    (fun p hp => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.filter_subset _ _)
    (fun y hy => by
      refine ⟨block3 a n L (blockIndex a n L y), ⟨Finset.mem_image_of_mem _ hy, Finset.mem_filter.2 ⟨hy, rfl⟩⟩,
        fun t ht => ?_⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 ht.1
      rw [(Finset.mem_filter.1 ht.2).2])
    (fun h => by
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
      have : y ∈ block3 a n L (blockIndex a n L y) := Finset.mem_filter.2 ⟨hy, rfl⟩
      rw [he] at this
      exact Finset.notMem_empty _ this)

variable {a n L}

lemma mem_blocks {Q : Finset (Fin 3 → ℤ)} :
    Q ∈ (blocks a n L).parts ↔ ∃ y ∈ cube a n, block3 a n L (blockIndex a n L y) = Q :=
  Finset.mem_image

lemma index_bounds (hL : 0 < L) (hn : L ≤ n) {y : Fin 3 → ℤ} (hy : y ∈ cube a n) (i : Fin 3) :
    a i + 1 + (blockIndex a n L y i * L : ℕ) ≤ y i ∧
      (blockIndex a n L y i < n / L - 1 → y i ≤ a i + ((blockIndex a n L y i + 1) * L : ℕ)) ∧
      y i < a i + 1 + (blockIndex a n L y i * L : ℕ) + 2 * L := by
  have hyi := mem_cube_iff.1 hy i
  set d := (y i - a i - 1).toNat with hd
  have hdy : (d : ℤ) = y i - a i - 1 := Int.toNat_of_nonneg (by omega)
  have hk : blockIndex a n L y i = min (d / L) (n / L - 1) := rfl
  have hm : d / L * L + d % L = d := Nat.div_add_mod' d L
  have hml : d % L < L := Nat.mod_lt _ hL
  have hq : 1 ≤ n / L := (Nat.one_le_div_iff hL).2 hn
  have hnm : n / L * L + n % L = n := Nat.div_add_mod' n L
  have hnl : n % L < L := Nat.mod_lt _ hL
  have hle : blockIndex a n L y i * L ≤ d := by
    rw [hk]
    exact (Nat.mul_le_mul_right L (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  refine ⟨by omega, fun h => ?_, ?_⟩
  · have e : blockIndex a n L y i = d / L := by
      rw [hk] at h ⊢
      omega
    rw [e, Nat.add_mul, one_mul]
    omega
  · have hlt : d < blockIndex a n L y i * L + 2 * L := by
      rcases le_total (d / L) (n / L - 1) with h | h
      · rw [hk, min_eq_left h]
        omega
      · rw [hk, min_eq_right h, Nat.sub_mul, one_mul]
        have : L ≤ n / L * L := Nat.le_mul_of_pos_left L (by omega)
        omega
    omega

lemma supDist_le_of_block (hL : 0 < L) (hn : L ≤ n) {y z : Fin 3 → ℤ} (hy : y ∈ cube a n) (hz : z ∈ cube a n)
    (h : blockIndex a n L y = blockIndex a n L z) : supDist y z ≤ 2 * L := by
  refine Finset.sup_le fun i _ => ?_
  have h1 := index_bounds hL hn hy i
  have h2 := index_bounds hL hn hz i
  rw [h] at h1
  omega

lemma isBox_blocks (hL : 0 < L) (hn : L ≤ n) : ∀ Q ∈ (blocks a n L).parts, IsBox Q := by
  intro Q hQ
  obtain ⟨y, hy, rfl⟩ := mem_blocks.1 hQ
  set k := blockIndex a n L y with hk
  have hq : 1 ≤ n / L := (Nat.one_le_div_iff hL).2 hn
  set hi : Fin 3 → ℤ := fun i => if k i < n / L - 1 then a i + ((k i + 1) * L : ℕ) else a i + n with hhi
  set lo : Fin 3 → ℤ := fun i => a i + 1 + (k i * L : ℕ) with hlo
  have hkn : ∀ i, (k i + 1) * L ≤ n := by
    intro i
    have h1 : k i ≤ n / L - 1 := min_le_right _ _
    exact (Nat.mul_le_mul_right L (by omega : k i + 1 ≤ n / L)).trans (Nat.div_mul_le_self _ _)
  have he : block3 a n L k = box lo hi := by
    ext z
    rw [block3, Finset.mem_filter, box, Finset.mem_Icc, Pi.le_def, Pi.le_def]
    constructor
    · rintro ⟨hz, hzk⟩
      have h := index_bounds hL hn hz
      rw [hzk] at h
      refine ⟨fun i => (h i).1, fun i => ?_⟩
      simp only [hhi]
      split_ifs with hc
      · exact (h i).2.1 hc
      · exact (mem_cube_iff.1 hz i).2
    · rintro ⟨h1, h2⟩
      have hz : z ∈ cube a n := by
        refine mem_cube_iff.2 fun i => ⟨?_, ?_⟩
        · have := h1 i
          simp only [hlo] at this
          omega
        · have := h2 i
          simp only [hhi] at this
          split_ifs at this with hc
          · have := hkn i
            omega
          · exact this
      refine ⟨hz, funext fun i => ?_⟩
      have h1i := h1 i
      have h2i := h2 i
      simp only [hlo] at h1i
      simp only [hhi] at h2i
      have hzi := mem_cube_iff.1 hz i
      set d := (z i - a i - 1).toNat with hd
      have hdz : (d : ℤ) = z i - a i - 1 := Int.toNat_of_nonneg (by omega)
      have hkd : k i * L ≤ d := by omega
      have hkq : k i ≤ n / L - 1 := min_le_right _ _
      change min (d / L) (n / L - 1) = k i
      split_ifs at h2i with hc
      · have hdk : d < (k i + 1) * L := by omega
        have e : d / L = k i := Nat.div_eq_of_lt_le hkd hdk
        omega
      · have : k i ≤ d / L := (Nat.le_div_iff_mul_le hL).2 hkd
        omega
  refine ⟨lo, hi, fun i => ?_, he⟩
  have hy' : y ∈ box lo hi := he ▸ Finset.mem_filter.2 ⟨hy, hk.symm⟩
  rw [box, Finset.mem_Icc] at hy'
  exact (hy'.1 i).trans (hy'.2 i)

end QD.Lib.CubeBlocks
