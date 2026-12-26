module

public import QD.Defs.M13.RowsEvent
public import QD.Proofs.RowsLeading.Bounds
public import QD.Lib.MatrixNorms
public import QD.Lib.MomentKernel

/-!
# Lemma 18.7: the errors of the proof, each as a power of `J`

Here `h = h_b = r J^{-ν₂}`, `τ = τ_b ≤ h^{-2}`, `Y = Y_{s_b}` with `‖Y‖₁ ≤ C h²` and `‖Y‖₂ ≤ C √h` (18.7),
and `ε = J^{-ν₂/5}`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.RowsLeading

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The first term of (18.12) (proof of Lemma 18.7): `|r^{-2} Y f_r| ≤ C J^{ν₁ - 2ν₂}`. -/
lemma first_term_le {J r ν₁ ν₂ CR : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hCR : 0 ≤ CR) (hν : ν₁ - 2 * ν₂ ≤ -(ν₂ / 5))
    (Y fr : Λ → ℂ) (hfr : ∀ x, ‖fr x‖ ≤ J ^ ν₁) (hY : ∑ x, ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2) :
    ‖((r ^ 2)⁻¹ : ℂ) * M13.rowPair Y fr‖ ≤ CR * J ^ (-(ν₂ / 5)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 : ‖M13.rowPair Y fr‖ ≤ J ^ ν₁ * (CR * (r * J ^ (-ν₂)) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hJ0.le _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_comm (J ^ ν₁)]
    exact mul_le_mul_of_nonneg_left (hfr x) (norm_nonneg _)
  have h2 : ‖((r ^ 2)⁻¹ : ℂ)‖ = (r ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [norm_mul, h2]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (sq_nonneg r))).trans ?_
  have e : (r ^ 2)⁻¹ * (J ^ ν₁ * (CR * (r * J ^ (-ν₂)) ^ 2)) = CR * J ^ (ν₁ - 2 * ν₂) := by
    rw [sub_eq_add_neg, Real.rpow_add hJ0, ← inv_mul_sq_length_rpow hJ0 hr]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν) hCR

/-- The continuation error from `s_b` applied to `f_r` (proof of Lemma 18.7, (18.11)). -/
lemma restart_le {J r ν₁ ν₂ CL η : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₁ : 0 ≤ ν₁) (hν₁1 : ν₁ ≤ 1)
    (hν₂1 : ν₂ ≤ 1) (hCL : 0 ≤ CL) (hη : 0 < η) (hηr : J ^ (-ν₁) ≤ r ^ 2 * η) (D : Matrix Λ Λ ℂ)
    (hD : ‖D‖ ≤ CL * (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) * heightLength 0 η ^ 2) (fr : Λ → ℂ)
    (hfr : ∑ x, ‖fr x‖ ^ 2 ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3) :
    √(∑ x, ‖(((r ^ 2)⁻¹ : ℂ) • (D *ᵥ fr)) x‖ ^ 2) ≤ r ^ (3 / 2 : ℝ) * (6 * CL * J ^ (-1 : ℝ)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ (by norm_num)).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  set L : ℝ := (r * J ^ (-ν₂)) ^ (-0.1 : ℝ) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg hJ0.le _)) _
  have hh : heightLength 0 η ^ 2 = η⁻¹ := by
    rw [heightLength, zero_add, ← Real.rpow_mul_natCast hη.le, ← Real.rpow_neg_one]
    norm_num
  have hinv : (r ^ 2)⁻¹ * η⁻¹ ≤ J ^ ν₁ := by
    rw [← mul_inv]
    refine (inv_anti₀ (Real.rpow_pos_of_pos hJ0 _) hηr).trans_eq ?_
    rw [Real.rpow_neg hJ0.le, inv_inv]
  have hf := sqrt_sample_le hJ hr1 hν₁ hfr
  have hDf : √(∑ x, ‖(D *ᵥ fr) x‖ ^ 2) ≤ CL * L * η⁻¹ * √(∑ x, ‖fr x‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le D fr)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    rw [hh] at hD
    exact h1.trans (mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg _))
  have e1 : √(∑ x, ‖(((r ^ 2)⁻¹ : ℂ) • (D *ᵥ fr)) x‖ ^ 2) = (r ^ 2)⁻¹ * √(∑ x, ‖(D *ᵥ fr) x‖ ^ 2) := by
    have h2 : ‖((r ^ 2)⁻¹ : ℂ)‖ = (r ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, h2, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 (sq_nonneg r))]
  have hsmall := length_rpow_small hJ hr hν₁1 hν₂1
  have e2 : J ^ (7 / 2 * ν₁) = J ^ ν₁ * J ^ (5 / 2 * ν₁) := by
    rw [← Real.rpow_add hJ0]
    ring_nf
  rw [← hL, e2] at hsmall
  rw [e1]
  calc (r ^ 2)⁻¹ * √(∑ x, ‖(D *ᵥ fr) x‖ ^ 2)
      ≤ (r ^ 2)⁻¹ * (CL * L * η⁻¹ * (6 * J ^ (5 / 2 * ν₁) * r ^ (3 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hDf.trans (mul_le_mul_of_nonneg_left hf ?_)) (inv_nonneg.2 (sq_nonneg r))
        exact mul_nonneg (mul_nonneg hCL hL0) (inv_nonneg.2 hη.le)
    _ = ((r ^ 2)⁻¹ * η⁻¹) * (6 * CL * L * J ^ (5 / 2 * ν₁) * r ^ (3 / 2 : ℝ)) := by ring
    _ ≤ J ^ ν₁ * (6 * CL * L * J ^ (5 / 2 * ν₁) * r ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = r ^ (3 / 2 : ℝ) * (6 * CL * (L * (J ^ ν₁ * J ^ (5 / 2 * ν₁)))) := by ring
    _ ≤ r ^ (3 / 2 : ℝ) * (6 * CL * J ^ (-1 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)

/-- The error of the field after multiplication by `τ Y S` (proof of Lemma 18.7):
`τ‖Y‖₂ · r^{3/2} X ≤ C J^{3ν₂/2} X`. -/
lemma field_term_le {J r ν₂ cr CR Cr CL τ : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hCR : 0 ≤ CR) (hCr : 0 ≤ Cr) (hCL : 0 ≤ CL)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ)) (hν : 3 / 2 * ν₂ - cr ≤ -(ν₂ / 5))
    (hν' : 3 / 2 * ν₂ - 1 ≤ -(ν₂ / 5)) {S : Matrix Λ Λ ℂ} (hS : ‖S‖ ≤ 1) (Y e : Λ → ℂ)
    (hY : √(∑ x, ‖Y x‖ ^ 2) ≤ CR * √(r * J ^ (-ν₂)))
    (he : √(∑ x, ‖e x‖ ^ 2) ≤ r ^ (3 / 2 : ℝ) * (Cr * J ^ (-cr) + 6 * CL * J ^ (-1 : ℝ))) :
    ‖(τ : ℂ) * M13.rowPair Y (S *ᵥ e)‖ ≤ CR * (Cr + 6 * CL) * J ^ (-(ν₂ / 5)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 := (norm_rowPair_mulVec_le S hS Y e).trans
    (mul_le_mul hY he (Real.sqrt_nonneg _) (mul_nonneg hCR (Real.sqrt_nonneg _)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
  refine (mul_le_mul hτ h1 (norm_nonneg _) (hτ0.trans hτ)).trans ?_
  have key := length_rpow_mul (ν₂ := ν₂) hJ0 hr
  have e1 : (r * J ^ (-ν₂)) ^ (-2 : ℝ) * (CR * √(r * J ^ (-ν₂)) *
      (r ^ (3 / 2 : ℝ) * (Cr * J ^ (-cr) + 6 * CL * J ^ (-1 : ℝ)))) =
      CR * (Cr * J ^ (3 / 2 * ν₂ - cr) + 6 * CL * J ^ (3 / 2 * ν₂ - 1)) := by
    rw [Real.rpow_sub hJ0, Real.rpow_sub hJ0, Real.rpow_one, Real.rpow_neg hJ0.le cr, Real.rpow_neg_one, ← key]
    ring
  rw [e1, mul_assoc CR, add_mul Cr]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCR
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν) hCr
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν') (mul_nonneg (by norm_num) hCL)

/-- The replacement of `Ψ_f(x/r)` by `Ψ_f(x₀/r)` (proof of Lemma 18.7): the error is
`C J^{6ν₁ - ν₂}`. -/
lemma position_term_le {J r ν₁ ν₂ CR C4 τ : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hCR : 0 ≤ CR) (hC4 : 0 ≤ C4) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ)) (hh : 1 ≤ r * J ^ (-ν₂)) (hν : 6 * ν₁ - ν₂ ≤ -(ν₂ / 5))
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (Y Ψ : Λ → ℂ) (I d w : Λ → ℝ) (Ψ₀ : ℂ) (hd : ∀ x, 0 ≤ d x)
    (hΨ : ∀ x y, S x y ≠ 0 → ‖Ψ y - Ψ₀‖ ≤ C4 * J ^ (6 * ν₁) * (2 * (1 + d x) / r))
    (hw : ∀ x, ∑ y, S x y * |I y| ≤ w x) (hw0 : ∀ x, 0 ≤ w x)
    (hY : ∑ x, w x * (1 + d x / (r * J ^ (-ν₂))) ^ 1 * ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2) :
    ‖(τ : ℂ) * (M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ) * Ψ y) -
        Ψ₀ * M13.rowPair Y (cplx S *ᵥ fun y => (I y : ℂ)))‖ ≤ 2 * C4 * CR * J ^ (-(ν₂ / 5)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  set h := r * J ^ (-ν₂) with hhdef
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh
  set K := C4 * J ^ (6 * ν₁) * (2 / r) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC4 (Real.rpow_nonneg hJ0.le _)) (div_nonneg zero_le_two hr.le)
  have h1 := norm_rowPair_position_le hS Y Ψ I (fun x => 1 + d x) w Ψ₀ hK0 (fun x => add_nonneg zero_le_one (hd x))
    (fun x y hxy => (hΨ x y hxy).trans_eq (by rw [hK]; ring)) hw
  have h2 : ∑ x, (1 + d x) * w x * ‖Y x‖ ≤ h * (CR * h ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hY hh0.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 : 1 + d x ≤ h * (1 + d x / h) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hh0.ne']
      linarith
    rw [pow_one]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (hw0 x)) (norm_nonneg _)).trans_eq ?_
    ring
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
  refine (mul_le_mul hτ h4 (norm_nonneg _) (hτ0.trans hτ)).trans ?_
  have e : h ^ (-2 : ℝ) * (K * (h * (CR * h ^ 2))) = 2 * C4 * CR * J ^ (6 * ν₁ - ν₂) := by
    have e1 : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
      rw [Real.rpow_neg hh0.le, Real.rpow_two]
    have e2 : J ^ (6 * ν₁ - ν₂) = J ^ (6 * ν₁) * J ^ (-ν₂) := by
      rw [sub_eq_add_neg, Real.rpow_add hJ0]
    have e3 : h / r = J ^ (-ν₂) := by
      rw [hhdef, mul_div_cancel_left₀ _ hr.ne']
    rw [e1, e2, ← e3, hK]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν) (by positivity)

/-- The replacement of `Im g_{s_J}(E)` by `v_b` (proof of Lemma 18.7): the error is
`C J^{6ν₁ - 1/4}`. -/
lemma field_value_term_le {J r ν₁ ν₂ CR C4 Ci τ : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hCR : 0 ≤ CR) (hC4 : 0 ≤ C4)
    (hCi : 0 ≤ Ci) (hτ0 : 0 ≤ τ) (hτ : τ ≤ (r * J ^ (-ν₂)) ^ (-2 : ℝ)) (hν : 6 * ν₁ - 1 / 4 ≤ -(ν₂ / 5))
    {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (Y u v : Λ → ℂ) (Ψ₀ : ℂ)
    (hΨ : ‖Ψ₀‖ ≤ C4 * J ^ (6 * ν₁)) (huv : ∀ y, ‖u y - v y‖ ≤ Ci * J ^ (-(1 / 4 : ℝ)))
    (hY : ∑ x, ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2) :
    ‖(τ : ℂ) * (Ψ₀ * (M13.rowPair Y (cplx S *ᵥ u) - M13.rowPair Y (cplx S *ᵥ v)))‖ ≤
      C4 * Ci * CR * J ^ (-(ν₂ / 5)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  set h := r * J ^ (-ν₂) with hhdef
  have hh0 : 0 < h := mul_pos hr (Real.rpow_pos_of_pos hJ0 _)
  have h1 := (norm_rowPair_sub_le hS hrow Y u v huv).trans
    (mul_le_mul_of_nonneg_left hY (mul_nonneg hCi (Real.rpow_nonneg hJ0.le _)))
  have h2 := mul_le_mul hΨ h1 (norm_nonneg _) (mul_nonneg hC4 (Real.rpow_nonneg hJ0.le _))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
  refine (mul_le_mul hτ h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hτ0.trans hτ)).trans ?_
  have e : h ^ (-2 : ℝ) * (C4 * J ^ (6 * ν₁) * (Ci * J ^ (-(1 / 4 : ℝ)) * (CR * h ^ 2))) =
      C4 * Ci * CR * J ^ (6 * ν₁ - 1 / 4) := by
    have e1 : h ^ (-2 : ℝ) = (h ^ 2)⁻¹ := by
      rw [Real.rpow_neg hh0.le, Real.rpow_two]
    rw [e1, sub_eq_add_neg (6 * ν₁), Real.rpow_add hJ0]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν) (by positivity)

/-- The term `Δ Y𝟙` times the solution (proof of Lemma 18.7): at most `C J^{7ν₁ - 2ν₂}`. -/
lemma gap_term_le {J r ν₁ ν₂ CR C4 : ℝ} (hJ : 1 ≤ J) (hr : 0 < r) (hC4 : 0 ≤ C4) (hν : 7 * ν₁ - 2 * ν₂ ≤ -(ν₂ / 5))
    (hCR : 0 ≤ CR) (Y : Λ → ℂ) (Ψ₀ Δ : ℂ) (hΨ : ‖Ψ₀‖ ≤ C4 * J ^ (6 * ν₁)) (hΔ : ‖Δ‖ ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹)
    (hY : ∑ x, ‖Y x‖ ≤ CR * (r * J ^ (-ν₂)) ^ 2) :
    ‖Ψ₀ * (Δ * ∑ x, Y x)‖ ≤ 2 * C4 * CR * J ^ (-(ν₂ / 5)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 := (norm_sum_le Finset.univ Y).trans hY
  have h2 := mul_le_mul hΔ h1 (norm_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hJ0.le _)) (inv_nonneg.2 (sq_nonneg r)))
  rw [norm_mul, norm_mul]
  refine (mul_le_mul hΨ h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hC4 (Real.rpow_nonneg hJ0.le _))).trans ?_
  have e : C4 * J ^ (6 * ν₁) * (2 * J ^ ν₁ * (r ^ 2)⁻¹ * (CR * (r * J ^ (-ν₂)) ^ 2)) =
      2 * C4 * CR * J ^ (7 * ν₁ - 2 * ν₂) := by
    have e1 : J ^ (7 * ν₁ - 2 * ν₂) = J ^ (6 * ν₁) * J ^ ν₁ * J ^ (-(2 * ν₂)) := by
      rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
      ring_nf
    rw [e1, ← inv_mul_sq_length_rpow hJ0 hr]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ hν) (by positivity)

/-- The sum of the errors for opposite signs: `τ Y S v_b = P - Δ Y𝟙` (proof of Lemma 18.7). -/
lemma sum_errors_le {lhs A T Tφ TI Tv P Δ Ysum Ψ₀ τ : ℂ} {e₁ e₂ e₃ e₄ e₅ e₆ : ℝ} (h1 : ‖lhs - A - τ * T‖ ≤ e₁)
    (h2 : ‖A‖ ≤ e₂) (h3 : ‖τ * (T - Tφ)‖ ≤ e₃) (h4 : ‖τ * (Tφ - Ψ₀ * TI)‖ ≤ e₄) (h5 : ‖τ * (Ψ₀ * (TI - Tv))‖ ≤ e₅)
    (h6 : ‖Ψ₀ * (Δ * Ysum)‖ ≤ e₆) (hid : P = Δ * Ysum + τ * Tv) : ‖lhs - P * Ψ₀‖ ≤ e₁ + e₂ + e₃ + e₄ + e₅ + e₆ := by
  have e : lhs - P * Ψ₀ = (lhs - A - τ * T) + A + τ * (T - Tφ) + τ * (Tφ - Ψ₀ * TI) + τ * (Ψ₀ * (TI - Tv)) -
      Ψ₀ * (Δ * Ysum) := by
    rw [hid]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le h1 h2) h3) h4) h5) h6)

end QD.RowsLeading
