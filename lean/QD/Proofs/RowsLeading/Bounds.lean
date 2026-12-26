module

public import QD.Defs.M13.RowsEvent
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 18.7: the estimates of the row against fields, and the powers of `J` (proof of Lemma 18.7)

The three comparisons of the proof for a row `Y` against `S` applied to a field: an `ℓ²` error of the field, the
replacement of `Ψ_f(x/r)` by `Ψ_f(x₀/r)`, and a uniform error of the field. Then the arithmetic of
`r`, `h_b = r J^{-ν₂}` and the powers of `J`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.RowsLeading

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `|Y A v| ≤ ‖Y‖₂ ‖v‖₂` for a contraction `A`. -/
lemma norm_rowPair_mulVec_le (A : Matrix Λ Λ ℂ) (hA : ‖A‖ ≤ 1) (Y v : Λ → ℂ) :
    ‖M13.rowPair Y (A *ᵥ v)‖ ≤ √(∑ x, ‖Y x‖ ^ 2) * √(∑ x, ‖v x‖ ^ 2) := by
  have h1 : ‖M13.rowPair Y (A *ᵥ v)‖ ≤ ∑ x, ‖Y x‖ * ‖(A *ᵥ v) x‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _)
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A v).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)

/-- The replacement of `Ψ(y)` by `Ψ₀` under `S`, at a cost `K d_x` on the range of `S`. -/
lemma norm_rowPair_position_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (Y Ψ : Λ → ℂ) (I d w : Λ → ℝ) (Ψ₀ : ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ x, 0 ≤ d x) (hΨ : ∀ x y, S x y ≠ 0 → ‖Ψ y - Ψ₀‖ ≤ K * d x)
    (hw : ∀ x, ∑ y, S x y * |I y| ≤ w x) :
    ‖M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ) * Ψ y) - Ψ₀ * M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ))‖ ≤
      K * ∑ x, d x * w x * ‖Y x‖ := by
  have e : M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ) * Ψ y) - Ψ₀ * M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ)) =
      ∑ x, Y x * ∑ y, (S x y : ℂ) * (I y : ℂ) * (Ψ y - Ψ₀) := by
    simp only [M13.rowPair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have h1 : ‖∑ y, (S x y : ℂ) * (I y : ℂ) * (Ψ y - Ψ₀)‖ ≤ K * d x * w x := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ y, ‖(S x y : ℂ) * (I y : ℂ) * (Ψ y - Ψ₀)‖ ≤ K * d x * (S x y * |I y|) := by
      intro y
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hS x y), Real.norm_eq_abs]
      by_cases h0 : S x y = 0
      · simp [h0]
      · rw [mul_comm (K * d x)]
        exact mul_le_mul_of_nonneg_left (hΨ x y h0) (mul_nonneg (hS x y) (abs_nonneg _))
    refine (Finset.sum_le_sum fun y _ => h2 y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hw x) (mul_nonneg hK (hd x))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq ?_
  ring

/-- A uniform error `δ` of the field costs `δ ‖Y‖₁` under a stochastic `S`. -/
lemma norm_rowPair_sub_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (Y u v : Λ → ℂ)
    {δ : ℝ} (h : ∀ y, ‖u y - v y‖ ≤ δ) :
    ‖M13.rowPair Y (cplx S *ᵥ u) - M13.rowPair Y (cplx S *ᵥ v)‖ ≤ δ * ∑ x, ‖Y x‖ := by
  have e : M13.rowPair Y (cplx S *ᵥ u) - M13.rowPair Y (cplx S *ᵥ v) =
      ∑ x, Y x * ∑ y, (S x y : ℂ) * (u y - v y) := by
    simp only [M13.rowPair, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have h1 : ‖∑ y, (S x y : ℂ) * (u y - v y)‖ ≤ δ := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ y, ‖(S x y : ℂ) * (u y - v y)‖ ≤ S x y * δ := by
      intro y
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS x y)]
      exact mul_le_mul_of_nonneg_left (h y) (hS x y)
    refine (Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_
    rw [← Finset.sum_mul, hrow x, one_mul]
  rw [norm_mul, mul_comm δ]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- A function on `ℝ³` with derivative bounded by `B` is `B`-Lipschitz. -/
lemma norm_sub_le_of_fderiv_le' {F : EuclideanSpace ℝ (Fin 3) → ℂ} {B : ℝ} (hF : ∀ u, DifferentiableAt ℝ F u)
    (hB : ∀ u, ‖fderiv ℝ F u‖ ≤ B) (u v : EuclideanSpace ℝ (Fin 3)) : ‖F v - F u‖ ≤ B * ‖v - u‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hF x) (fun x _ => hB x) (Set.mem_univ u)
    (Set.mem_univ v)

/-! ### Powers of `J` and of `h_b = r J^{-ν₂}` -/

/-- `(r²)⁻¹ h² = J^{-2ν₂}`. -/
lemma inv_mul_sq_length_rpow {J r ν₂ : ℝ} (hJ : 0 < J) (hr : 0 < r) :
    (r ^ 2)⁻¹ * (r * J ^ (-ν₂)) ^ 2 = J ^ (-(2 * ν₂)) := by
  have e : (J ^ (-ν₂)) ^ 2 = J ^ (-(2 * ν₂)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, e, inv_mul_cancel_left₀ (pow_ne_zero 2 hr.ne')]

/-- `h^{-2} √h r^{3/2} = J^{3ν₂/2}`. -/
lemma length_rpow_mul {J r ν₂ : ℝ} (hJ : 0 < J) (hr : 0 < r) :
    (r * J ^ (-ν₂)) ^ (-2 : ℝ) * √(r * J ^ (-ν₂)) * r ^ (3 / 2 : ℝ) = J ^ (3 / 2 * ν₂) := by
  have hh : 0 < r * J ^ (-ν₂) := mul_pos hr (Real.rpow_pos_of_pos hJ _)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh, Real.mul_rpow hr.le (Real.rpow_nonneg hJ.le _), ← Real.rpow_mul hJ.le,
    mul_right_comm, ← Real.rpow_add hr]
  have e1 : (-2 : ℝ) + 1 / 2 + 3 / 2 = 0 := by norm_num
  have e2 : -ν₂ * (-2 + 1 / 2) = 3 / 2 * ν₂ := by ring
  rw [e1, e2, Real.rpow_zero, one_mul]

/-- `‖f_r‖₂ ≤ 6 J^{5ν₁/2} r^{3/2}` from `K²(2rK + 1)³` with `K = J^{ν₁}`. -/
lemma sqrt_sample_le {J r ν₁ A : ℝ} (hJ : 1 ≤ J) (hr : 1 ≤ r) (hν₁ : 0 ≤ ν₁)
    (hA : A ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3) :
    √A ≤ 6 * J ^ (5 / 2 * ν₁) * r ^ (3 / 2 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  set K := J ^ ν₁ with hK
  have hK1 : 1 ≤ K := Real.one_le_rpow hJ hν₁
  have hrK : 1 ≤ r * K := one_le_mul_of_one_le_of_one_le hr hK1
  have e1 : (J ^ (5 / 2 * ν₁)) ^ 2 = K ^ 5 := by
    rw [hK, ← Real.rpow_mul_natCast hJ0.le, ← Real.rpow_mul_natCast hJ0.le]
    congr 1
    push_cast
    ring
  have e2 : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast r 3]
    congr 1
    push_cast
    ring
  rw [Real.sqrt_le_left (by positivity)]
  refine hA.trans ?_
  have h3 : (2 * (r * K) + 1) ^ 3 ≤ (3 * (r * K)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg K)).trans ?_
  have e3 : (6 * J ^ (5 / 2 * ν₁) * r ^ (3 / 2 : ℝ)) ^ 2 = 36 * (K ^ 5 * r ^ 3) := by
    rw [mul_pow, mul_pow, e1, e2]
    ring
  rw [e3]
  have h4 : 0 ≤ K ^ 5 * r ^ 3 := by positivity
  linear_combination 9 * h4

/-- The continuation error from `s_b` is at most `J^{-1}`: `h_b^{-0.1} J^{7ν₁/2} ≤ J^{-1}`. -/
lemma length_rpow_small {J r ν₁ ν₂ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₁ : ν₁ ≤ 1) (hν₂ : ν₂ ≤ 1) :
    (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) * J ^ (7 / 2 * ν₁) ≤ J ^ (-1 : ℝ) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 : J ^ (199 : ℝ) ≤ r * J ^ (-ν₂) := by
    have e : J ^ (199 : ℝ) = J ^ (200 : ℝ) * J ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hJ0]
      norm_num
    rw [e]
    exact mul_le_mul hr (Real.rpow_le_rpow_of_exponent_le hJ (neg_le_neg hν₂)) (Real.rpow_nonneg hJ0.le _)
      ((Real.rpow_nonneg hJ0.le _).trans hr)
  have h2 : (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) ≤ J ^ (199 * (-0.1) : ℝ) := by
    rw [Real.rpow_mul hJ0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) h1 (by norm_num)
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hJ0.le _)).trans ?_
  rw [← Real.rpow_add hJ0]
  refine Real.rpow_le_rpow_of_exponent_le hJ ?_
  norm_num
  linarith

end QD.RowsLeading
