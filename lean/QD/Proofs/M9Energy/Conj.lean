module

public import QD.Defs.M1.Matrices
public import QD.Lib.Schur
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Exponential

/-!
# Conjugation by exponential weights (Combes-Thomas)

Tools for the band approximation used in the proof of Lemma 14.11 (the approximation is
that of the proof of Lemma 14.10 ): the conjugate `e^{d} Z e^{-d}`, Schur's test by row and column sums, and the bound for
the conjugate of an inverse.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Energy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The conjugate `e^{d} Z e^{-d}` of a matrix by exponential weights. -/
@[expose] noncomputable def cj (d : n → ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => (Real.exp (d i - d j) : ℂ) * Z i j

omit [Fintype n] [DecidableEq n] in
lemma cj_apply (d : n → ℝ) (Z : Matrix n n ℂ) (i j : n) : cj d Z i j = (Real.exp (d i - d j) : ℂ) * Z i j := rfl

omit [DecidableEq n] in
lemma cj_mul (d : n → ℝ) (Z W : Matrix n n ℂ) : cj d (Z * W) = cj d Z * cj d W := by
  ext i j
  simp only [cj_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : Real.exp (d i - d j) = Real.exp (d i - d k) * Real.exp (d k - d j) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h]
  push_cast
  ring

omit [Fintype n] in
lemma cj_one (d : n → ℝ) : cj d (1 : Matrix n n ℂ) = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [cj_apply]
  · simp [cj_apply, h]

omit [Fintype n] [DecidableEq n] in
lemma cj_add (d : n → ℝ) (Z W : Matrix n n ℂ) : cj d (Z + W) = cj d Z + cj d W := by
  ext i j
  simp only [cj_apply, Matrix.add_apply, mul_add]

omit [Fintype n] [DecidableEq n] in
lemma cj_sub (d : n → ℝ) (Z W : Matrix n n ℂ) : cj d (Z - W) = cj d Z - cj d W := by
  ext i j
  simp only [cj_apply, Matrix.sub_apply, mul_sub]

omit [Fintype n] [DecidableEq n] in
lemma cj_smul (d : n → ℝ) (c : ℂ) (Z : Matrix n n ℂ) : cj d (c • Z) = c • cj d Z := by
  ext i j
  simp only [cj_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype n] [DecidableEq n] in
lemma cj_transpose (d : n → ℝ) (Z : Matrix n n ℂ) : cj d Zᵀ = (cj (fun i => -d i) Z)ᵀ := by
  ext i j
  simp only [cj_apply, Matrix.transpose_apply]
  ring_nf

lemma cj_diagonal_mul (d : n → ℝ) (f : n → ℂ) (Z : Matrix n n ℂ) :
    cj d (Matrix.diagonal f * Z) = Matrix.diagonal f * cj d Z := by
  ext i j
  simp only [cj_apply, Matrix.diagonal_mul]
  ring

/-- The conjugate of an inverse, when conjugation changes the matrix little. -/
lemma norm_cj_le_of_mul_eq_one (d : n → ℝ) {A B : Matrix n n ℂ} (hAB : A * B = 1) {b : ℝ} (hb : 0 < b) (hB : ‖B‖ ≤ b)
    (hE : ‖cj d A - A‖ ≤ 1 / (2 * b)) : ‖cj d B‖ ≤ 2 * b := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  have h1 : cj d A * cj d B = 1 := by rw [← cj_mul, hAB, cj_one]
  have h2 : cj d B = B - B * ((cj d A - A) * cj d B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, Matrix.mul_one, ← Matrix.mul_assoc B A, hBA, Matrix.one_mul]
    abel
  have h3 : ‖B * ((cj d A - A) * cj d B)‖ ≤ b * (1 / (2 * b) * ‖cj d B‖) := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hB ?_ (norm_nonneg _) hb.le)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have h4 : b * (1 / (2 * b) * ‖cj d B‖) = ‖cj d B‖ / 2 := by field_simp
  have h5 : ‖cj d B‖ ≤ ‖B‖ + ‖B * ((cj d A - A) * cj d B)‖ := by
    conv_lhs => rw [h2]
    exact norm_sub_le _ _
  linarith

/-- A matrix with row and column sums at most one and range `D` changes by at most `2θD` under conjugation by weights of
slope `θ`. -/
lemma norm_cj_sub_le_of_range (d : n → ℝ) (A : Matrix n n ℂ) (ρ : n → n → ℝ) {θ D : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hθD : θ * D ≤ 1) (hd : ∀ i j, |d i - d j| ≤ θ * ρ i j) (hA : ∀ i j, A i j ≠ 0 → ρ i j ≤ D)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ 1) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ 1) : ‖cj d A - A‖ ≤ 2 * θ * D := by
  have he : ∀ i j, ‖(cj d A - A) i j‖ ≤ 2 * θ * D * ‖A i j‖ := by
    intro i j
    have e : (cj d A - A) i j = ((Real.exp (d i - d j) - 1 : ℝ) : ℂ) * A i j := by
      rw [Matrix.sub_apply, cj_apply]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne (A i j) 0 with h0 | h0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : |d i - d j| ≤ θ * D := (hd i j).trans (mul_le_mul_of_nonneg_left (hA i j h0) hθ)
    refine (Real.abs_exp_sub_one_le (h1.trans hθD)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2 : 0 ≤ 2 * θ * D := by positivity
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ h2 (fun i => ?_) (fun j => ?_)
  · refine (Finset.sum_le_sum fun j _ => he i j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right h2 (hrow i)
  · refine (Finset.sum_le_sum fun i _ => he i j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right h2 (hcol j)

/-- A matrix with bounded row and column sums and exponentially decaying entries changes little under conjugation by weights of
small slope. -/
lemma norm_cj_sub_le_of_decay (d : n → ℝ) (A : Matrix n n ℂ) (ρ : n → n → ℝ) {θ₁ θ₂ R W B : ℝ} (hθ₂ : 0 ≤ θ₂)
    (hθ : θ₂ ≤ θ₁) (hR : θ₂ * R ≤ 1) (hR0 : 0 ≤ R) (hB : 0 ≤ B) (hW : 0 ≤ W) (hρ : ∀ i j, 0 ≤ ρ i j)
    (hd : ∀ i j, |d i - d j| ≤ θ₂ * ρ i j) (hA : ∀ i j, ‖A i j‖ ≤ B * Real.exp (-(2 * θ₁ * ρ i j)))
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ W) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ W) :
    ‖cj d A - A‖ ≤ 2 * θ₂ * R * W + Fintype.card n * (B * Real.exp (-(θ₁ * R))) := by
  set P : ℝ := B * Real.exp (-(θ₁ * R)) with hP
  have hP0 : 0 ≤ P := mul_nonneg hB (Real.exp_nonneg _)
  have he : ∀ i j, ‖(cj d A - A) i j‖ ≤ 2 * θ₂ * R * ‖A i j‖ + P := by
    intro i j
    have e : (cj d A - A) i j = ((Real.exp (d i - d j) - 1 : ℝ) : ℂ) * A i j := by
      rw [Matrix.sub_apply, cj_apply]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt (ρ i j) R with h | h
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hP0
      have h1 : |d i - d j| ≤ θ₂ * R := (hd i j).trans (mul_le_mul_of_nonneg_left h hθ₂)
      refine (Real.abs_exp_sub_one_le (h1.trans hR)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_
      have h1 : |Real.exp (d i - d j) - 1| ≤ Real.exp (θ₂ * ρ i j) := by
        have h2 : Real.exp (d i - d j) ≤ Real.exp (θ₂ * ρ i j) :=
          Real.exp_le_exp.2 ((le_abs_self _).trans (hd i j))
        have h3 : 1 ≤ Real.exp (θ₂ * ρ i j) := Real.one_le_exp (mul_nonneg hθ₂ (hρ i j))
        rw [abs_le]
        constructor
        · linarith [Real.exp_pos (d i - d j)]
        · linarith
      refine (mul_le_mul h1 (hA i j) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB
      have h4 : θ₂ * ρ i j ≤ θ₁ * ρ i j := mul_le_mul_of_nonneg_right hθ (hρ i j)
      have h5 : θ₁ * R ≤ θ₁ * ρ i j := mul_le_mul_of_nonneg_left h.le (hθ₂.trans hθ)
      linarith
  have h0 : 0 ≤ 2 * θ₂ * R * W + Fintype.card n * P := by positivity
  have hsum : ∀ f : n → ℝ, ∑ k, f k ≤ W → ∑ k, (2 * θ₂ * R * f k + P) ≤ 2 * θ₂ * R * W + Fintype.card n * P := by
    intro f hf
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) le_rfl
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ h0 (fun i => ?_) (fun j => ?_)
  · exact (Finset.sum_le_sum fun j _ => he i j).trans (hsum _ (hrow i))
  · exact (Finset.sum_le_sum fun i _ => he i j).trans (hsum _ (hcol j))

end QD.M9Energy
