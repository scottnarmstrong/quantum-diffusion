module

public import QD.Lib.SchattenSum
public import QD.Lib.Box
public import QD.Lib.PersistShared
public import QD.Defs.M4.Tests
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Persistence: the Schatten test from one doubling interval to the next

Proposition 8.11 (Step 5): "A box of `𝒦(2h₀)` has side length `min(n, ⌈16h₀⁴⌉) ≤
16 min(n, ⌈h₀⁴⌉)`, so it is the union of at most `16³` disjoint boxes, each contained in a box of `𝒦(h₀)`. By the triangle
inequality for `‖·‖_{2q_pol}` its restricted norms are at most `16³ (…)^{1/2} 𝖿h²`." The triangle inequality and the ideal
property (`‖P_B‖ ≤ 1`) are clauses of `SchattenInequalities` (`QD.SchattenInequalities.Stmt`).

`QD.Persist.schatten_double`: if both restricted norms of `Φ` are at most `Y` on every box of `𝒦(h₀)`, they are at most `16³ Y` on
every box of `𝒦(2h₀)`.
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace QD.Persist

open QD.Lib.SchattenSum QD.Lib.SchattenNorm QD.Lib.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `P_B = P_B P_Q = P_Q P_B` for `B ⊆ Q`. -/
lemma orbProjSet_mul_of_subset {B Q : Finset (Fin 3 → ℤ)} (h : B ⊆ Q) :
    (orbProjSet M B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbProjSet M B * orbProjSet M Q ∧
      (orbProjSet M B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = orbProjSet M Q * orbProjSet M B := by
  unfold orbProjSet
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  constructor <;> congr 1 <;> funext p <;> by_cases hb : p.1.1 ∈ B
  · simp [hb, h hb]
  · simp [hb]
  · simp [hb, h hb]
  · simp [hb]

/-- `P_Q = ∑_j P_{B_j}` for the partition `B_j = {x ∈ Q : f x = j}`. -/
lemma orbProjSet_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : Finset (Fin 3 → ℤ)) (f : (Fin 3 → ℤ) → κ) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = ∑ j, orbProjSet M (Q.filter fun x => f x = j) := by
  ext p p'
  rw [Matrix.sum_apply]
  unfold orbProjSet
  simp only [diagonal_apply]
  by_cases hpp : p = p'
  · subst hpp
    simp only [↓reduceIte, mem_filter]
    by_cases hq : p.1.1 ∈ Q
    · simp only [hq, true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      simp
    · simp [hq]
  · simp [hpp]

/-- The side of a box of `𝒦(2h₀)` is at most `16` times that of a box of `𝒦(h₀)`. -/
lemma side_double_le {n : ℕ} {h₀ : ℝ} :
    min n ⌈(2 * h₀) ^ 4⌉₊ ≤ 16 * min n ⌈h₀ ^ 4⌉₊ := by
  have hc : ⌈(2 * h₀) ^ 4⌉₊ ≤ 16 * ⌈h₀ ^ 4⌉₊ := by
    rw [Nat.ceil_le]
    push_cast
    rw [mul_pow]
    norm_num
    linarith [Nat.le_ceil (h₀ ^ 4)]
  rcases le_total n ⌈h₀ ^ 4⌉₊ with h1 | h1
  · rw [min_eq_left h1]
    omega
  · rw [min_eq_right h1]
    omega

/-- **The covering of a box by `16³` boxes of a sixteenth of its side.** A box `Q ⊆ Λ` with sides at most `16 s'` in a cube of
side `n ≥ s' ≥ 1` is covered by boxes `C j ⊆ Λ` of side `s'`, `j ∈ (Fin 16)³`, with `x ∈ C (f x)` for `x ∈ Q`. -/
lemma exists_cover {n : ℕ} (hcube : IsCubeOfSide Λ n) {s' : ℕ} (hs1 : 1 ≤ s') (hsn : s' ≤ n) {Q : Finset (Fin 3 → ℤ)}
    (hQΛ : Q ⊆ Λ) {lo hi : Fin 3 → ℤ} (hlh : lo ≤ hi) (hQ : Q = box lo hi) (hside : ∀ i, boxSide lo hi i ≤ 16 * s') :
    ∃ f : (Fin 3 → ℤ) → (Fin 3 → Fin 16), ∃ C : (Fin 3 → Fin 16) → Finset (Fin 3 → ℤ),
      (∀ j, C j ⊆ Λ ∧ ∃ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' ∧ C j = box lo' hi' ∧ ∀ i, boxSide lo' hi' i = s') ∧
      ∀ x ∈ Q, x ∈ C (f x) := by
  obtain ⟨a, rfl⟩ := hcube
  have hloΛ : lo ∈ cube a n := hQΛ (by rw [hQ, mem_box_iff]; exact fun i => ⟨le_rfl, hlh i⟩)
  rw [cube, mem_box_iff] at hloΛ
  let f : (Fin 3 → ℤ) → (Fin 3 → Fin 16) := fun x i => ⟨min 15 ((x i - lo i) / s').toNat, by omega⟩
  let c : (Fin 3 → Fin 16) → Fin 3 → ℤ := fun j i => min (lo i + (j i : ℕ) * s') (a i + n - s' + 1)
  refine ⟨f, fun j => box (c j) (c j + fun _ => (s' : ℤ) - 1), fun j => ⟨?_, c j, _, ?_, rfl, fun i => ?_⟩, ?_⟩
  · intro y hy
    rw [mem_box_iff] at hy
    rw [cube, mem_box_iff]
    intro i
    have h1 := (hy i).1
    have h2 := (hy i).2
    have h3 := (hloΛ i).1
    simp only [Pi.add_apply, c] at h1 h2 ⊢
    have hj : (0 : ℤ) ≤ ((j i : ℕ) : ℤ) * s' := by positivity
    generalize ((j i : ℕ) : ℤ) * s' = m at h1 h2 hj
    omega
  · intro i
    simp only [Pi.add_apply]
    omega
  · simp only [boxSide, Pi.add_apply]
    ring
  · intro x hx
    rw [hQ, mem_box_iff] at hx
    have hxΛ : x ∈ cube a n := hQΛ (by rw [hQ, mem_box_iff]; exact hx)
    rw [cube, mem_box_iff] at hxΛ
    rw [mem_box_iff]
    intro i
    have hs : (0 : ℤ) < s' := by exact_mod_cast hs1
    have hd0 : 0 ≤ x i - lo i := by linarith [(hx i).1]
    have hside' := hside i
    simp only [boxSide] at hside'
    have hq0 : 0 ≤ (x i - lo i) / s' := Int.ediv_nonneg hd0 hs.le
    have hlt : (x i - lo i) / s' < 16 := by
      rw [Int.ediv_lt_iff_lt_mul hs]
      linarith [(hx i).2]
    have hf : (((f x i : Fin 16) : ℕ) : ℤ) = (x i - lo i) / s' := by
      simp only [f]
      omega
    have hlow := Int.ediv_mul_le (x i - lo i) hs.ne'
    have hupp := Int.lt_ediv_add_one_mul_self (x i - lo i) hs
    simp only [Pi.add_apply, c]
    rw [hf]
    have h3 := (hxΛ i).2
    rw [add_mul, one_mul] at hupp
    generalize (x i - lo i) / s' * s' = m at hlow hupp ⊢
    omega

/-- **Step 5: the restricted Schatten norms on the boxes of the next doubling interval.** If both restricted norms of `Φ`
are at most `Y` on every box of `𝒦(h₀)`, they are at most `16³ Y` on every box of `𝒦(2h₀)`. -/
theorem schatten_double (hSI : QD.SchattenInequalities.Stmt) {n : ℕ} (hcube : IsCubeOfSide Λ n) (hn : 1 ≤ n) {h₀ : ℝ}
    (hh₀ : 0 < h₀) {p : ℝ} (hp : 1 ≤ p) (Φ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {Y : ℝ}
    (hY : ∀ Λ', M4.IsContinuationBox Λ n h₀ Λ' →
      max (schattenNorm p (orbProjSet M Λ' * Φ)) (schattenNorm p (Φ * orbProjSet M Λ')) ≤ Y)
    {Q : Finset (Fin 3 → ℤ)} (hQ : M4.IsContinuationBox Λ n (2 * h₀) Q) :
    max (schattenNorm p (orbProjSet M Q * Φ)) (schattenNorm p (Φ * orbProjSet M Q)) ≤ 16 ^ 3 * Y := by
  classical
  obtain ⟨hQΛ, lo, hi, hlh, rfl, hside⟩ := hQ
  have hs1 : 1 ≤ min n ⌈h₀ ^ 4⌉₊ := le_min hn (Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity))
  obtain ⟨f, C, hC, hfC⟩ := exists_cover hcube hs1 (min_le_left _ _) hQΛ hlh rfl fun i => by
    rw [hside i]
    exact_mod_cast side_double_le
  have hCbox : ∀ j, M4.IsContinuationBox Λ n h₀ (C j) := fun j => by
    obtain ⟨h1, lo', hi', h2, h3, h4⟩ := hC j
    exact ⟨h1, lo', hi', h2, h3, fun i => by rw [h4 i]⟩
  let B : (Fin 3 → Fin 16) → Finset (Fin 3 → ℤ) := fun j => (box lo hi).filter fun x => f x = j
  have hBC : ∀ j, B j ⊆ C j := fun j x hx => by
    rw [mem_filter] at hx
    rw [← hx.2]
    exact hfC x hx.1
  have hsum := orbProjSet_eq_sum (Λ := Λ) (M := M) (box lo hi) f
  have hcard : (∑ _j : Fin 3 → Fin 16, Y) = 16 ^ 3 * Y := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine max_le ?_ ?_
  · rw [hsum, Finset.sum_mul, ← hcard]
    refine (schattenNorm_sum_le hSI hp _ _).trans (sum_le_sum fun j _ => ?_)
    rw [(orbProjSet_mul_of_subset (Λ := Λ) (M := M) (hBC j)).1, mul_assoc]
    refine ((hSI _ _ _).2.2.2.2.2.1 p hp _ _).trans ?_
    calc ‖(orbProjSet M (B j) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ * schattenNorm p (orbProjSet M (C j) * Φ)
        ≤ 1 * schattenNorm p (orbProjSet M (C j) * Φ) :=
          mul_le_mul_of_nonneg_right (QD.Lib.PersistShared.norm_orbProjSet_le _) (schattenNorm_nonneg _ _)
      _ ≤ Y := by rw [one_mul]; exact (le_max_left _ _).trans (hY _ (hCbox j))
  · rw [hsum, Finset.mul_sum, ← hcard]
    refine (schattenNorm_sum_le hSI hp _ _).trans (sum_le_sum fun j _ => ?_)
    rw [(orbProjSet_mul_of_subset (Λ := Λ) (M := M) (hBC j)).2, ← mul_assoc]
    refine ((hSI _ _ _).2.2.2.2.2.2.1 p hp _ _).trans ?_
    calc schattenNorm p (Φ * orbProjSet M (C j)) * ‖(orbProjSet M (B j) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖
        ≤ schattenNorm p (Φ * orbProjSet M (C j)) * 1 :=
          mul_le_mul_of_nonneg_left (QD.Lib.PersistShared.norm_orbProjSet_le _) (schattenNorm_nonneg _ _)
      _ ≤ Y := by rw [mul_one]; exact (le_max_right _ _).trans (hY _ (hCbox j))

end QD.Persist
