module

public import QD.Lib.MatrixBasics
public import QD.Lib.NormSq
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lemma 10.11: the Euclidean norms of the rows of a matrix

`rowNorm A x = (∑_w |A(x,w)|²)^{1/2}`, the quantity of `‖·‖_{2→∞}` row by row, and the bounds of a product used in
Step 1 and Step 2 of the proof (proof of Lemma 10.11): by the absolute row sums of the left factor and the row norms of the
right factor, or by the row norm of the left factor and the operator norm of the right factor.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Rows

variable {m n : Type*} [Fintype n]

/-- The Euclidean norm of the row `x` of a matrix. -/
noncomputable def rowNorm (A : Matrix m n ℂ) (x : m) : ℝ :=
  √(∑ w, ‖A x w‖ ^ 2)

lemma rowNorm_nonneg (A : Matrix m n ℂ) (x : m) : 0 ≤ rowNorm A x :=
  Real.sqrt_nonneg _

lemma rowNorm_eq_norm (A : Matrix m n ℂ) (x : m) :
    rowNorm A x = ‖(WithLp.toLp 2 (A x) : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma rowNorm_add_le (A B : Matrix m n ℂ) (x : m) : rowNorm (A + B) x ≤ rowNorm A x + rowNorm B x := by
  rw [rowNorm_eq_norm, rowNorm_eq_norm, rowNorm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 (A x) : EuclideanSpace ℂ n) (WithLp.toLp 2 (B x))

lemma rowNorm_smul (c : ℂ) (A : Matrix m n ℂ) (x : m) : rowNorm (c • A) x = ‖c‖ * rowNorm A x := by
  rw [rowNorm_eq_norm, rowNorm_eq_norm, ← norm_smul]
  rfl

/-- A row bounded entry by entry. -/
lemma rowNorm_le_of_le (A : Matrix m n ℂ) (x : m) (e : n → ℝ) (h : ∀ w, ‖A x w‖ ≤ e w) :
    rowNorm A x ≤ √(∑ w, e w ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (h w) 2)

/-- The absolute row sums of a product. -/
lemma sum_norm_mul_le [Fintype m] {l : Type*} (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : l) {b : ℝ}
    (hB : ∀ y, ∑ w, ‖B y w‖ ≤ b) : ∑ w, ‖(A * B) x w‖ ≤ (∑ y, ‖A x y‖) * b := by
  calc ∑ w, ‖(A * B) x w‖ ≤ ∑ w, ∑ y, ‖A x y‖ * ‖B y w‖ := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _)
    _ = ∑ y, ‖A x y‖ * ∑ w, ‖B y w‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ y, ‖A x y‖ * b := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)
    _ = (∑ y, ‖A x y‖) * b := (Finset.sum_mul _ _ _).symm

/-- The row of a product, by the absolute row sum of the left factor and the row norms of the right factor. -/
lemma rowNorm_mul_le_rows [Fintype m] {l : Type*} (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : l) {b : ℝ}
    (hB : ∀ y, rowNorm B y ≤ b) : rowNorm (A * B) x ≤ (∑ y, ‖A x y‖) * b := by
  have e : (WithLp.toLp 2 ((A * B) x) : EuclideanSpace ℂ n) =
      ∑ y, A x y • (WithLp.toLp 2 (B y) : EuclideanSpace ℂ n) := by
    ext w
    simp [Matrix.mul_apply]
  rw [rowNorm_eq_norm, e]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_smul, ← rowNorm_eq_norm]
  exact mul_le_mul_of_nonneg_left (hB y) (norm_nonneg _)

variable [DecidableEq n]

/-- The row of a product, by the row norm of the left factor and the operator norm of the right factor. -/
lemma rowNorm_mul_le_op {l : Type*} (A : Matrix l n ℂ) (B : Matrix n n ℂ) (x : l) :
    rowNorm (A * B) x ≤ rowNorm A x * ‖B‖ := by
  have e : (WithLp.toLp 2 ((A * B) x) : EuclideanSpace ℂ n) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) Bᵀ (WithLp.toLp 2 (A x)) := by
    rw [Matrix.toEuclideanCLM_toLp]
    congr 1
    ext w
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [rowNorm_eq_norm, e, rowNorm_eq_norm, mul_comm]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact QD.Lib.MatrixBasics.norm_transpose_le_self B

end QD.M6Rows
