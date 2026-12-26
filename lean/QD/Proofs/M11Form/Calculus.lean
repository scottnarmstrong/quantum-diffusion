module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Nat.Choose.Sum
public import QD.Lib.MatrixBasics

/-!
# Lemma 16.5, Step 4: commutators with a diagonal weight

A weighted Schur test, and the calculus of the matrices `((a x - a y)^k Z x y)`, `k ≤ 200`: they are bounded for sums, products,
transposes and inverses of matrices for which they are bounded ("The product rule and (16.11) therefore give the bounds
through order 200" ).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Form

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Schur test with a weight on the rows: `|A x y| ≤ u x q x y`, the rows of `q ≥ 0` sum to at most one and
`∑ₓ u x² q x y ≤ β²` for every column. This is Jensen's inequality in each row followed by summation (proof of Lemma
16.5). -/
lemma norm_le_of_weighted (A : Matrix n n ℂ) (u : n → ℝ) (q : n → n → ℝ) {β : ℝ} (hβ : 0 ≤ β) (hq : ∀ x y, 0 ≤ q x y)
    (hA : ∀ x y, ‖A x y‖ ≤ u x * q x y) (hrow : ∀ x, ∑ y, q x y ≤ 1) (hcol : ∀ y, ∑ x, u x ^ 2 * q x y ≤ β ^ 2) :
    ‖A‖ ≤ β := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hβ fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hβ (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have key : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ^ 2 ≤ ∑ y, u x ^ 2 * q x y * ‖v.ofLp y‖ ^ 2 := by
    intro x
    have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp x‖ ≤ u x * ∑ y, q x y * ‖v.ofLp y‖ := by
      rw [Matrix.ofLp_toEuclideanCLM, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA x y) (norm_nonneg _)
    have h2 : (∑ y, q x y * ‖v.ofLp y‖) ^ 2 ≤ (∑ y, q x y) * ∑ y, q x y * ‖v.ofLp y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hq x y)
        (fun y _ => mul_nonneg (hq x y) (sq_nonneg _)) fun y _ => le_of_eq (by ring)
    have h3 : (∑ y, q x y * ‖v.ofLp y‖) ^ 2 ≤ ∑ y, q x y * ‖v.ofLp y‖ ^ 2 :=
      h2.trans (mul_le_of_le_one_left (Finset.sum_nonneg fun y _ => mul_nonneg (hq x y) (sq_nonneg _)) (hrow x))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)

/-- The matrix of order `k` of the commutator of `Z` with the diagonal weight `a`. -/
def dpow (a : n → ℂ) (k : ℕ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun x y => (a x - a y) ^ k * Z x y

/-- All commutators of order at most `200` are bounded by `b`. -/
def DBd (a : n → ℂ) (Z : Matrix n n ℂ) (b : ℝ) : Prop :=
  ∀ k ≤ 200, ‖dpow a k Z‖ ≤ b

variable {a : n → ℂ} {A B Z : Matrix n n ℂ} {α β : ℝ}

omit [Fintype n] [DecidableEq n] in
lemma dpow_zero (a : n → ℂ) (Z : Matrix n n ℂ) : dpow a 0 Z = Z := by
  ext x y
  simp [dpow]

omit [Fintype n] in
lemma dpow_one_of_ne (a : n → ℂ) {k : ℕ} (hk : k ≠ 0) : dpow a k (1 : Matrix n n ℂ) = 0 := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp [dpow, hk]
  · simp [dpow, Matrix.one_apply_ne h]

omit [DecidableEq n] in
/-- The product rule (proof of Lemma 16.5). -/
lemma dpow_mul (a : n → ℂ) (k : ℕ) (A B : Matrix n n ℂ) :
    dpow a k (A * B) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • (dpow a j A * dpow a (k - j) B) := by
  ext x y
  simp only [dpow, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : a x - a y = (a x - a z) + (a z - a y) := by ring
  rw [e, add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma DBd.nonneg (h : DBd a Z β) : 0 ≤ β :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

lemma DBd.norm_le (h : DBd a Z β) : ‖Z‖ ≤ β := by
  have h0 := h 0 (Nat.zero_le _)
  rwa [dpow_zero] at h0

lemma DBd.mono (h : DBd a Z α) (hab : α ≤ β) : DBd a Z β :=
  fun k hk => (h k hk).trans hab

lemma norm_one_matrix_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma dbd_one (a : n → ℂ) : DBd a (1 : Matrix n n ℂ) 1 := by
  intro k _
  rcases eq_or_ne k 0 with rfl | hk
  · rw [dpow_zero]
    exact norm_one_matrix_le
  · rw [dpow_one_of_ne a hk, norm_zero]
    exact zero_le_one

lemma DBd.add (hA : DBd a A α) (hB : DBd a B β) : DBd a (A + B) (α + β) := by
  intro k hk
  have e : dpow a k (A + B) = dpow a k A + dpow a k B := by
    ext x y
    simp [dpow, mul_add]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hA k hk) (hB k hk))

lemma DBd.smul (hA : DBd a A α) (c : ℂ) : DBd a (c • A) (‖c‖ * α) := by
  intro k hk
  have e : dpow a k (c • A) = c • dpow a k A := by
    ext x y
    simp only [dpow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e, norm_smul]
  exact mul_le_mul_of_nonneg_left (hA k hk) (norm_nonneg _)

lemma DBd.sub (hA : DBd a A α) (hB : DBd a B β) : DBd a (A - B) (α + β) := by
  have h := hA.add (hB.smul (-1))
  rwa [norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h

lemma DBd.transpose (hA : DBd a A α) : DBd a Aᵀ α := by
  intro k hk
  have e : dpow a k Aᵀ = (-1 : ℂ) ^ k • (dpow a k A)ᵀ := by
    ext x y
    simp only [dpow, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_sub]
  rw [e, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (hA k hk)

lemma DBd.mul (hA : DBd a A α) (hB : DBd a B β) : DBd a (A * B) (2 ^ 200 * (α * β)) := by
  intro k hk
  have hαβ : 0 ≤ α * β := mul_nonneg hA.nonneg hB.nonneg
  rw [dpow_mul]
  have h1 : ∀ j ∈ Finset.range (k + 1), ‖(k.choose j : ℂ) • (dpow a j A * dpow a (k - j) B)‖ ≤
      (k.choose j : ℝ) * (α * β) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [norm_smul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hA j (by omega)) (hB (k - j) (by omega)) (norm_nonneg _) hA.nonneg)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hαβ
  have h2 : ∑ j ∈ Finset.range (k + 1), k.choose j ≤ 2 ^ 200 := by
    rw [Nat.sum_range_choose]
    exact Nat.pow_le_pow_right two_pos hk
  exact_mod_cast h2

/-- The bound of the commutators of an inverse. -/
def invBound (α c : ℝ) : ℝ := c * (2 ^ 200 * (1 + α * c)) ^ 200

/-- "Commuting through an inverse inserts the negative commutator of the original matrix between two copies of its inverse"
(proof of Lemma 16.5). -/
lemma DBd.inv {c : ℝ} (hA : DBd a A α) (hu : IsUnit A) (hc : ‖A⁻¹‖ ≤ c) : DBd a A⁻¹ (invBound α c) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hα := hA.nonneg
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  set R : ℝ := 2 ^ 200 * (1 + α * c) with hR
  have hαc : 0 ≤ α * c := mul_nonneg hα hc0
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (le_add_of_nonneg_right hαc)
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have key : ∀ k ≤ 200, ‖dpow a k A⁻¹‖ ≤ c * R ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | m
      · rw [dpow_zero, pow_zero, mul_one]
        exact hc
      set W := ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose (j + 1) : ℂ) • (dpow a (j + 1) A * dpow a (m + 1 - (j + 1)) A⁻¹) with hW
      have h0 : W + A * dpow a (m + 1) A⁻¹ = 0 := by
        have h := dpow_mul a (m + 1) A A⁻¹
        rw [Matrix.mul_nonsing_inv _ hdet, dpow_one_of_ne a (Nat.succ_ne_zero m), Finset.sum_range_succ',
          Nat.choose_zero_right, Nat.cast_one, one_smul, dpow_zero, Nat.sub_zero] at h
        exact h.symm
      have e : dpow a (m + 1) A⁻¹ = -(A⁻¹ * W) := by
        rw [eq_neg_of_add_eq_zero_left h0, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      have hW' : ‖W‖ ≤ 2 ^ (m + 1) * (α * (c * R ^ m)) := by
        have h1 : ∀ j ∈ Finset.range (m + 1),
            ‖((m + 1).choose (j + 1) : ℂ) • (dpow a (j + 1) A * dpow a (m + 1 - (j + 1)) A⁻¹)‖ ≤
              ((m + 1).choose (j + 1) : ℝ) * (α * (c * R ^ m)) := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [norm_smul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (norm_mul_le _ _).trans (mul_le_mul (hA _ (by omega)) ?_ (norm_nonneg _) hα)
          exact (ih _ (by omega) (by omega)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) hc0)
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hα (mul_nonneg hc0 (pow_nonneg hR0 _)))
        have h2 : ∑ j ∈ Finset.range (m + 1), (m + 1).choose (j + 1) ≤ 2 ^ (m + 1) := by
          rw [← Nat.sum_range_choose (m + 1), Finset.sum_range_succ' (fun j => (m + 1).choose j)]
          exact Nat.le_add_right _ _
        exact_mod_cast h2
      have h3 : 2 ^ (m + 1) * (α * c) ≤ R :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hk) (le_add_of_nonneg_left zero_le_one) hαc (by positivity)
      rw [e, norm_neg]
      refine (norm_mul_le _ _).trans ((mul_le_mul hc hW' (norm_nonneg _) hc0).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hc0
      calc 2 ^ (m + 1) * (α * (c * R ^ m)) = (2 ^ (m + 1) * (α * c)) * R ^ m := by ring
        _ ≤ R * R ^ m := mul_le_mul_of_nonneg_right h3 (pow_nonneg hR0 _)
        _ = R ^ (m + 1) := (pow_succ' R m).symm
  intro k hk
  exact (key k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hk) hc0)

/-- Commutators of a matrix dominated by a weighted average whose entries join points where the weight differs by at most one. -/
lemma dbd_of_weighted (a : n → ℂ) (Z : Matrix n n ℂ) (u : n → ℝ) (q : n → n → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hq : ∀ x y, 0 ≤ q x y) (hZ : ∀ x y, ‖Z x y‖ ≤ u x * q x y) (hnear : ∀ x y, q x y ≠ 0 → ‖a x - a y‖ ≤ 1)
    (hrow : ∀ x, ∑ y, q x y ≤ 1) (hcol : ∀ y, ∑ x, u x ^ 2 * q x y ≤ β ^ 2) : DBd a Z β := by
  intro k _
  refine norm_le_of_weighted _ u q hβ hq (fun x y => ?_) hrow hcol
  refine le_trans ?_ (hZ x y)
  rw [dpow, Matrix.of_apply, norm_mul, norm_pow]
  by_cases h : q x y = 0
  · have h0 : ‖Z x y‖ = 0 := le_antisymm (by simpa [h] using hZ x y) (norm_nonneg _)
    rw [h0, mul_zero]
  · exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hnear x y h))

end QD.M11Form
