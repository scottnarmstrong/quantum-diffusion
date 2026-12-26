module

public import QD.Defs.M13.RowsEvent

/-!
# Lemma 18.6: norm inequalities for rows, tests and matrices on the sites

* `norm_rowPair_le`: `|Y f| ≤ ‖Y‖₂ ‖f‖₂` (Cauchy–Schwarz);
* `norm_rowPair_le_sum`: `|Y f| ≤ ‖Y‖₁ ‖f‖_∞`;
* `vecNorm2_mulVec_le_schur`: the Schur test, `‖A u‖₂ ≤ a ‖u‖₂` when all absolute row and column sums are at most `a`;
* `norm_mulVec_le_rowSum`: `|(A u)_x| ≤ a ‖u‖_∞` when all absolute row sums are at most `a`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.RowsTestCore

open QD.M13 (rowPair)

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Cauchy–Schwarz for the row against a test. -/
lemma norm_rowPair_le (Y f : Λ → ℂ) : ‖rowPair Y f‖ ≤ √(∑ x, ‖Y x‖ ^ 2) * √(∑ x, ‖f x‖ ^ 2) := by
  unfold rowPair
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The row against a bounded test. -/
lemma norm_rowPair_le_sum (Y f : Λ → ℂ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) : ‖rowPair Y f‖ ≤ (∑ x, ‖Y x‖) * B := by
  unfold rowPair
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)

/-- A pointwise bound of `A u` by the absolute row sums. -/
lemma norm_mulVec_le_rowSum (A : Matrix Λ Λ ℂ) {a B : ℝ} (hrow : ∀ x, ∑ y, ‖A x y‖ ≤ a) (hB : 0 ≤ B)
    {u : Λ → ℂ} (hu : ∀ y, ‖u y‖ ≤ B) (x : Λ) : ‖(A *ᵥ u) x‖ ≤ a * B := by
  unfold Matrix.mulVec dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y, ‖A x y * u y‖ ≤ ∑ y, ‖A x y‖ * B := Finset.sum_le_sum fun y _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)
    _ = (∑ y, ‖A x y‖) * B := by rw [Finset.sum_mul]
    _ ≤ a * B := mul_le_mul_of_nonneg_right (hrow x) hB

/-- **The Schur test**: absolute row and column sums at most `a` bound the Euclidean operator norm by `a`. -/
lemma vecNorm2_mulVec_le_schur (A : Matrix Λ Λ ℂ) {a : ℝ} (ha : 0 ≤ a) (hrow : ∀ x, ∑ y, ‖A x y‖ ≤ a)
    (hcol : ∀ y, ∑ x, ‖A x y‖ ≤ a) (u : Λ → ℂ) : √(∑ x, ‖(A *ᵥ u) x‖ ^ 2) ≤ a * √(∑ x, ‖u x‖ ^ 2) := by
  rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _)) two_ne_zero, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have key : ∀ x, ‖(A *ᵥ u) x‖ ^ 2 ≤ a * ∑ y, ‖A x y‖ * ‖u y‖ ^ 2 := by
    intro x
    have h1 : ‖(A *ᵥ u) x‖ ≤ ∑ y, ‖A x y‖ * ‖u y‖ := by
      unfold Matrix.mulVec dotProduct
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _)
    have h2 : (∑ y, ‖A x y‖ * ‖u y‖) ^ 2 ≤ (∑ y, ‖A x y‖) * ∑ y, ‖A x y‖ * ‖u y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => norm_nonneg _)
        (fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun y _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)

end QD.Lib.RowsTestCore
