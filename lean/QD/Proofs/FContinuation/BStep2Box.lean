module

public import QD.Lib.Box
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Int.Interval

/-!
# Proposition 11.5, Step 2: the boxes of the partition and their enlargements

Source: ("Partition `Λ` into boxes with sides comparable to `n'` ... the enlargement by `n'` ... by
`n''`"). The cube `a + {1, …, n}³` is cut into the blocks of side `L` indexed by `j = ⌊(x - a - 1)/L⌋` (`blockIdx`); the block
`j` enlarged by `R` is `blockBox a L R j`, a box of side `L + 2R` (`isBoxWithSidesAtMost_blockBox`) containing every site of
index `j` (`mem_blockBox_blockIdx`). A site lies in the enlargements of at most `(2(R/L + 1) + 1)³` blocks
(`card_filter_mem_blockBox_le`), and a site outside the enlargement by `R` of the block of `s` is farther than `R` from `s`
(`lt_supDist_of_not_mem`).
-/

@[expose] public section

namespace QD.FContinuation

open QD.Lib.Box

/-- The block index `⌊(x - a - 1)/L⌋` of a site. -/
def blockIdx (a : Fin 3 → ℤ) (L : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => (x i - a i - 1) / L

/-- The block of index `j` and side `L`, enlarged by `R`. -/
def blockBox (a : Fin 3 → ℤ) (L R : ℕ) (j : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  box (fun i => a i + 1 + L * j i - R) (fun i => a i + L * j i + L + R)

variable {a : Fin 3 → ℤ} {L R : ℕ}

lemma mem_blockBox_iff {j x : Fin 3 → ℤ} :
    x ∈ blockBox a L R j ↔ ∀ i, a i + 1 + L * j i - R ≤ x i ∧ x i ≤ a i + L * j i + L + R :=
  mem_box_iff _ _ _

/-- The block of side `L` enlarged by `R` has sides `L + 2R`. -/
lemma isBoxWithSidesAtMost_blockBox (hL : 0 < L) (j : Fin 3 → ℤ) : IsBoxWithSidesAtMost ((L : ℝ) + 2 * R) (blockBox a L R j) := by
  refine ⟨_, _, fun i => ?_, rfl, fun i => ?_⟩
  · simp only
    have : (1 : ℤ) ≤ L := by exact_mod_cast hL
    nlinarith [(Nat.cast_nonneg R : (0 : ℤ) ≤ R)]
  · simp only [boxSide]
    push_cast
    linarith

/-- The division facts `L⌊y/L⌋ ≤ y < L⌊y/L⌋ + L`. -/
lemma mul_ediv_bounds (hL : 0 < L) (y : ℤ) : (L : ℤ) * (y / L) ≤ y ∧ y < (L : ℤ) * (y / L) + L := by
  have h1 := Int.mul_ediv_add_emod y L
  have h2 := Int.emod_nonneg y (show (L : ℤ) ≠ 0 by exact_mod_cast hL.ne')
  have h3 := Int.emod_lt_of_pos y (show (0 : ℤ) < L by exact_mod_cast hL)
  constructor <;> linarith

/-- A site lies in the enlargement of its own block. -/
lemma mem_blockBox_blockIdx (hL : 0 < L) (x : Fin 3 → ℤ) : x ∈ blockBox a L R (blockIdx a L x) := by
  rw [mem_blockBox_iff]
  intro i
  obtain ⟨h1, h2⟩ := mul_ediv_bounds hL (x i - a i - 1)
  simp only [blockIdx]
  constructor <;> linarith [(Nat.cast_nonneg R : (0 : ℤ) ≤ R)]

/-- The enlargements are nested. -/
lemma blockBox_mono {R' : ℕ} (h : R ≤ R') (j : Fin 3 → ℤ) : blockBox a L R j ⊆ blockBox a L R' j := by
  intro x hx
  rw [mem_blockBox_iff] at hx ⊢
  have : (R : ℤ) ≤ R' := by exact_mod_cast h
  exact fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- One coordinate of the overlap count. -/
lemma coord_near (hL : 0 < L) {y j : ℤ} (h1 : y - L + 1 - R ≤ L * j) (h2 : L * j ≤ y + R) :
    y / L - (R / L + 1 : ℤ) ≤ j ∧ j ≤ y / L + (R / L + 1 : ℤ) := by
  obtain ⟨hy1, hy2⟩ := mul_ediv_bounds hL y
  obtain ⟨hR1, hR2⟩ := mul_ediv_bounds hL (R : ℤ)
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL
  constructor
  · by_contra h
    have hj : j ≤ y / L - (R : ℤ) / L - 2 := by linarith [show j < y / L - ((R : ℤ) / L + 1) from not_le.1 h]
    have := mul_le_mul_of_nonneg_left hj hL0.le
    nlinarith
  · by_contra h
    have hj : y / L + (R : ℤ) / L + 2 ≤ j := by linarith [show y / L + ((R : ℤ) / L + 1) < j from not_le.1 h]
    have := mul_le_mul_of_nonneg_left hj hL0.le
    nlinarith

/-- **The overlap of the enlarged blocks**: a site lies in at most `(2(R/L + 1) + 1)³` of them. -/
lemma card_filter_mem_blockBox_le (hL : 0 < L) (T : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) :
    (T.filter fun j => x ∈ blockBox a L R j).card ≤ (2 * (R / L + 1) + 1) ^ 3 := by
  set d : ℤ := (R : ℤ) / L + 1 with hd
  set b := blockIdx a L x with hb
  have hsub : T.filter (fun j => x ∈ blockBox a L R j) ⊆ Finset.Icc (fun i => b i - d) (fun i => b i + d) := by
    intro j hj
    have hx := mem_blockBox_iff.1 (Finset.mem_filter.1 hj).2
    rw [Finset.mem_Icc]
    have key : ∀ i, b i - d ≤ j i ∧ j i ≤ b i + d := fun i =>
      coord_near hL (y := x i - a i - 1) (by linarith [(hx i).2]) (by linarith [(hx i).1])
    exact ⟨fun i => (key i).1, fun i => (key i).2⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Pi.card_Icc]
  have hd0 : 0 ≤ d := by
    have : (0 : ℤ) ≤ (R : ℤ) / L := Int.ediv_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have e : ∀ i : Fin 3, (Finset.Icc (b i - d) (b i + d)).card = 2 * (R / L + 1) + 1 := fun i => by
    rw [Int.card_Icc]
    have : (b i + d + 1 - (b i - d)) = ((2 * (R / L + 1) + 1 : ℕ) : ℤ) := by
      rw [hd]
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A site outside the enlargement by `R` of the block of `s` is farther than `R` from `s`. -/
lemma lt_supDist_of_not_mem (hL : 0 < L) {x s : Fin 3 → ℤ} (hx : x ∉ blockBox a L R (blockIdx a L s)) :
    R < supDist x s := by
  have hs := mem_blockBox_iff.1 (mem_blockBox_blockIdx (a := a) (R := 0) hL s)
  rw [mem_blockBox_iff] at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have hle : (x i - s i).natAbs ≤ supDist x s :=
    Finset.le_sup (f := fun i => (x i - s i).natAbs) (Finset.mem_univ i)
  have habs : ((x i - s i).natAbs : ℤ) = |x i - s i| := Int.natCast_natAbs _
  have hgt : (R : ℤ) < |x i - s i| := by
    have h0 := hs i
    push_cast at h0
    by_cases h : a i + 1 + L * blockIdx a L s i - R ≤ x i
    · have := hi h
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith [not_le.1 h]) (neg_le_abs _)
  have : (R : ℤ) < supDist x s := lt_of_lt_of_le (habs ▸ hgt) (by exact_mod_cast hle)
  exact_mod_cast this

end QD.FContinuation
