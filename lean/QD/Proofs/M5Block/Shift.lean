module

public import QD.Proofs.M5Block.Det

/-!
# Matrices with imaginary part at most `-t` (for Lemma 9.8)

For `A` Hermitian, `B ⪰ 0` and `t > 0`, the matrix `D = A - iB - it` satisfies `‖D v‖ ≥ t ‖v‖`; hence `det D ≠ 0` and
`|det(D - i)/det D| ≤ (1 + 1/t)^N`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The quadratic form of a Hermitian matrix is real. -/
lemma im_form_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h : star v ⬝ᵥ (A *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ v)) := by
    conv_lhs => rw [Matrix.star_dotProduct]
    rw [Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.1 h.symm

/-- `‖(A - iB - it) v‖ ≥ t ‖v‖` for `A` Hermitian, `B ⪰ 0`, `t ≥ 0`. -/
lemma le_nv_mulVec_shift {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (v : n → ℂ) : t * nv v ≤ nv ((A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v) := by
  set D := A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ)
  have hBv := hB.dotProduct_mulVec_nonneg v
  have hBim : (star v ⬝ᵥ (B *ᵥ v)).im = 0 := ((Complex.nonneg_iff.1 hBv).2).symm
  have hBre : 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re := (Complex.nonneg_iff.1 hBv).1
  have hform : star v ⬝ᵥ (D *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) - Complex.I * (star v ⬝ᵥ (B *ᵥ v)) -
      (Complex.I * t) * (star v ⬝ᵥ v) := by
    simp only [D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  have him : (star v ⬝ᵥ (D *ᵥ v)).im = -((star v ⬝ᵥ (B *ᵥ v)).re + t * nv v ^ 2) := by
    rw [hform, nv_sq]
    have h1 := im_form_eq_zero hA v
    have h2 : (star v ⬝ᵥ v).im = 0 := by
      rw [QD.Lib.MatrixBasics.star_dotProduct_self, Complex.ofReal_im]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, h1, hBim, h2]
    ring
  have hle : t * nv v ^ 2 ≤ nv v * nv (D *ᵥ v) := by
    calc t * nv v ^ 2 ≤ |(star v ⬝ᵥ (D *ᵥ v)).im| := by
          rw [him, abs_neg, abs_of_nonneg (by positivity)]
          linarith
      _ ≤ ‖star v ⬝ᵥ (D *ᵥ v)‖ := Complex.abs_im_le_norm _
      _ ≤ nv v * nv (D *ᵥ v) := QD.Lib.DetBounds.norm_dot_le_nv _ _
  rcases (nv_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact nv_nonneg _
  · have : nv v * (t * nv v) ≤ nv v * nv (D *ᵥ v) := by nlinarith
    exact le_of_mul_le_mul_left this h0

lemma det_shift_ne_zero {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0 := by
  have h := pow_le_norm_det ht.le (le_nv_mulVec_shift hA hB ht.le)
  intro h0
  rw [h0, norm_zero] at h
  exact absurd h (not_le.2 (pow_pos ht _))

/-- `|det(D - i)/det D| ≤ (1 + 1/t)^N` for `D = A - iB - it`. -/
lemma norm_det_div_shift_le {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ‖(A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ) - Complex.I • (1 : Matrix n n ℂ)).det /
        (A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ)).det‖ ≤ (1 + 1 / t) ^ Fintype.card n := by
  set D := A - Complex.I • B - (Complex.I * t : ℂ) • (1 : Matrix n n ℂ) with hD
  have hdet : D.det ≠ 0 := det_shift_ne_zero hA hB ht
  have hU : IsUnit D.det := isUnit_iff_ne_zero.2 hdet
  have hfac : D - Complex.I • (1 : Matrix n n ℂ) = D * (1 - Complex.I • D⁻¹) := by
    rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hU]
  rw [hfac, Matrix.det_mul, mul_div_cancel_left₀ _ hdet]
  refine norm_det_le_pow (by positivity) fun v => ?_
  have hinv : t * nv (D⁻¹ *ᵥ v) ≤ nv v := by
    have := le_nv_mulVec_shift hA hB ht.le (D⁻¹ *ᵥ v)
    rwa [← hD, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec] at this
  have h1 : nv (D⁻¹ *ᵥ v) ≤ nv v / t := by rw [le_div_iff₀ ht]; linarith
  calc nv ((1 - Complex.I • D⁻¹) *ᵥ v) = nv (v - Complex.I • (D⁻¹ *ᵥ v)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    _ ≤ nv v + nv (Complex.I • (D⁻¹ *ᵥ v)) := nv_sub_le _ _
    _ = nv v + nv (D⁻¹ *ᵥ v) := by rw [nv_smul, Complex.norm_I, one_mul]
    _ ≤ nv v + nv v / t := by linarith
    _ = (1 + 1 / t) * nv v := by field_simp

end QD.M5Block
