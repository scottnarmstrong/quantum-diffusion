module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Defs.M1.Matrices

/-!
# Embedding matrices: norms of submatrices and of padded blocks

The `0/1` matrix of an injective map is an isometry, so a submatrix along injective maps has operator norm at most that of the
matrix, and a matrix padded by zeros along injective maps has operator norm at most that of the block. The Hilbert–Schmidt norm of
a matrix whose entries are entries of another along injective maps is at most the other's. Used for the change of cube in the
proof of Lemma 14.5 ("the auxiliary matrix … agrees with `H^Λ_1` on the entries with both ends
in `Ω⁺`").
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.M9Cells

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq n]
  [DecidableEq m'] [DecidableEq n']

/-- The `0/1` matrix of a map `f : m' → m`: entry `1` at `(f j, j)`. -/
def embedMat (f : m' → m) : Matrix m m' ℂ :=
  fun i j => if f j = i then 1 else 0

omit [Fintype m'] in
lemma embedMat_conjTranspose_mul {f : m' → m} (hf : Function.Injective f) : (embedMat f)ᴴ * embedMat f = 1 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, embedMat, one_apply]
  have h : ∀ i, star (if f a = i then (1 : ℂ) else 0) * (if f b = i then 1 else 0) =
      if i = f a then (if a = b then 1 else 0) else 0 := by
    intro i
    by_cases ha : f a = i
    · subst ha
      by_cases hab : a = b
      · subst hab
        simp
      · have : f b ≠ f a := fun h => hab (hf h).symm
        simp [this, hab]
    · simp [ha, Ne.symm ha]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma norm_one_le : ‖(1 : Matrix m' m' ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ => by simp

lemma norm_embedMat_le {f : m' → m} (hf : Function.Injective f) : ‖embedMat f‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (embedMat f)
  rw [embedMat_conjTranspose_mul hf] at h
  have h1 := norm_one_le (m' := m')
  rw [h] at h1
  nlinarith [norm_nonneg (embedMat f)]

omit [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] in
lemma submatrix_eq_mul (A : Matrix m n ℂ) (f : m' → m) (g : n' → n) :
    A.submatrix f g = (embedMat f)ᴴ * A * embedMat g := by
  ext a b
  simp only [submatrix_apply, mul_apply, conjTranspose_apply, embedMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma norm_submatrix_le (A : Matrix m n ℂ) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  rw [submatrix_eq_mul]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  rw [l2_opNorm_conjTranspose]
  have h1 := norm_embedMat_le hf
  have h2 := norm_embedMat_le hg
  have h3 := norm_nonneg A
  nlinarith [norm_nonneg (embedMat f), norm_nonneg (embedMat g), mul_nonneg (norm_nonneg (embedMat f)) h3]

lemma norm_pad_le (B : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖embedMat f * B * (embedMat g)ᴴ‖ ≤ ‖B‖ := by
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  rw [l2_opNorm_conjTranspose]
  have h1 := norm_embedMat_le hf
  have h2 := norm_embedMat_le hg
  have h3 := norm_nonneg B
  nlinarith [norm_nonneg (embedMat f), norm_nonneg (embedMat g), mul_nonneg (norm_nonneg (embedMat f)) h3]

omit [Fintype m] [Fintype n] in
/-- The entries of a padded block: the block's entry at `(f a, g b)`, zero off the ranges. -/
lemma pad_apply_map (B : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) (a : m') (b : n') : (embedMat f * B * (embedMat g)ᴴ) (f a) (g b) = B a b := by
  simp only [mul_apply, conjTranspose_apply, embedMat, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e1 : ∀ x : m', (f x = f a) ↔ x = a := fun x => hf.eq_iff
  have e2 : ∀ y : n', (g y = g b) ↔ y = b := fun y => hg.eq_iff
  simp [e1, e2, Finset.sum_ite_eq']

omit [Fintype m] [Fintype n] [DecidableEq m'] [DecidableEq n'] in
lemma pad_apply_of_not_left (B : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} {i : m} (hi : ∀ a, f a ≠ i) (j : n) :
    (embedMat f * B * (embedMat g)ᴴ) i j = 0 := by
  simp [mul_apply, embedMat, hi]

omit [Fintype m] [Fintype n] [DecidableEq m'] [DecidableEq n'] in
lemma pad_apply_of_not_right (B : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} (i : m) {j : n} (hj : ∀ b, g b ≠ j) :
    (embedMat f * B * (embedMat g)ᴴ) i j = 0 := by
  simp [mul_apply, embedMat, hj]

omit [Fintype m] [Fintype n] in
/-- A matrix equal to the padded block at the image points and zero elsewhere is the padded block. -/
lemma eq_pad (Z : Matrix m n ℂ) (B : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) (h1 : ∀ a b, Z (f a) (g b) = B a b) (h2 : ∀ i j, (∀ a, f a ≠ i) ∨ (∀ b, g b ≠ j) → Z i j = 0) :
    Z = embedMat f * B * (embedMat g)ᴴ := by
  ext i j
  by_cases hi : ∃ a, f a = i
  · by_cases hj : ∃ b, g b = j
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [h1, pad_apply_map B hf hg]
    · push Not at hj
      rw [h2 i j (Or.inr hj), pad_apply_of_not_right B i hj]
  · push Not at hi
    rw [h2 i j (Or.inl hi), pad_apply_of_not_left B hi]

omit [DecidableEq m'] in
lemma sum_comp_le {g : m' → m} (hg : Function.Injective g) (F : m → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ a, F (g a) ≤ ∑ j, F j := by
  rw [← Finset.sum_image (fun a _ b _ h => hg h)]
  exact Finset.sum_le_univ_sum_of_nonneg hF

omit [DecidableEq m'] [DecidableEq n'] in
/-- The Hilbert–Schmidt norm of a matrix whose entries are entries of `Z` along injective maps is at most `‖Z‖_HS`. -/
lemma hsNorm_le_of_entries (Z : Matrix m n ℂ) (Z' : Matrix m' n' ℂ) {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ a b, Z' a b = Z (f a) (g b)) : hsNorm Z' ≤ hsNorm Z := by
  unfold hsNorm
  refine Real.sqrt_le_sqrt ?_
  simp only [h]
  refine (Finset.sum_le_sum fun a _ => sum_comp_le hg (fun j => ‖Z (f a) j‖ ^ 2) fun _ => by positivity).trans ?_
  exact sum_comp_le hf (fun i => ∑ j, ‖Z i j‖ ^ 2) fun _ => by positivity

end QD.M9Cells
