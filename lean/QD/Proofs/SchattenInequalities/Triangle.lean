module

public import QD.Proofs.SchattenInequalities.Holder

/-!
# The triangle inequality for Schatten norms

For `X : Matrix m n ℂ` with `X^* X = U diag(λ) U^*` and `p ≥ 1`, the matrix `W = U diag(λ^{(p-2)/2}) U^* X^*` (with
`0^{s} = 0` for `s ≠ 0`, Mathlib's convention) has `Tr(XW) = ∑ λ^{p/2} = ‖X‖_p^p` and `W W^* = U diag(λ^{p-1}) U^*`, so
`‖W‖_{p'} = ‖X‖_p^{p-1}` for `p > 1` and `‖W‖ ≤ 1` for `p = 1`. With `X = A + B` and trace Hölder,
`‖X‖_p^p = Re Tr(AW) + Re Tr(BW) ≤ (‖A‖_p + ‖B‖_p) ‖X‖_p^{p-1}`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The dual element `W = U diag(λ^s) U^* X^*`. -/
noncomputable def dualW (X : Matrix m n ℂ) (s : ℝ) : Matrix n m ℂ :=
  ((isHermitian_conjTranspose_mul_self X).eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)) *
    ((isHermitian_conjTranspose_mul_self X).eigenvectorUnitary : Matrix n n ℂ)ᴴ * Xᴴ

omit [DecidableEq m] in
theorem trace_mul_dualW (X : Matrix m n ℂ) (s : ℝ) :
    (X * dualW X s).trace = ((∑ i, gram X i ^ s * gram X i : ℝ) : ℂ) := by
  set hG := isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  set E : Matrix n n ℂ := diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ))
  calc (X * dualW X s).trace = (U * E * Uᴴ * Xᴴ * X).trace := trace_mul_comm _ _
    _ = (U * (E * (Uᴴ * (Xᴴ * X)))).trace := by simp only [Matrix.mul_assoc]
    _ = (E * (Uᴴ * (Xᴴ * X)) * U).trace := trace_mul_comm _ _
    _ = (E * (Uᴴ * (Xᴴ * X) * U)).trace := by simp only [Matrix.mul_assoc]
    _ = ((∑ i, gram X i ^ s * gram X i : ℝ) : ℂ) := by
      rw [star_mul_mul_eigenvectorUnitary hG, diagonal_mul_diagonal, trace_diagonal]
      push_cast
      rfl

omit [DecidableEq m] in
theorem dualW_mul_conjTranspose (X : Matrix m n ℂ) (s : ℝ) :
    dualW X s * (dualW X s)ᴴ =
      ((isHermitian_conjTranspose_mul_self X).eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((gram X i ^ s * gram X i * gram X i ^ s : ℝ) : ℂ)) *
        ((isHermitian_conjTranspose_mul_self X).eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  set hG := isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hE : (diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)))ᴴ = diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  have hD := star_mul_mul_eigenvectorUnitary hG
  unfold dualW
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, hE]
  calc U * diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)) * Uᴴ * Xᴴ *
        (X * (U * (diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)) * Uᴴ)))
      = U * (diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ)) * (Uᴴ * (Xᴴ * X) * U) *
          diagonal (fun i => ((gram X i ^ s : ℝ) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hD, diagonal_mul_diagonal, diagonal_mul_diagonal]
      push_cast
      rfl

/-- `x^s x = x^{s+1}` for `x ≥ 0`, `s + 1 ≠ 0`. -/
theorem rpow_mul_self {x s : ℝ} (hx : 0 ≤ x) (hs : s + 1 ≠ 0) : x ^ s * x = x ^ (s + 1) :=
  (Real.rpow_add_one' hx hs).symm

omit [DecidableEq m] in
/-- `Re Tr(X W) = ‖X‖_p^p` for `p > 0`, `W = dualW X ((p-2)/2)`. -/
theorem re_trace_mul_dualW {p : ℝ} (hp : 0 < p) (X : Matrix m n ℂ) :
    (X * dualW X ((p - 2) / 2)).trace.re = schattenNorm p X ^ p := by
  rw [trace_mul_dualW, Complex.ofReal_re, schattenNorm_rpow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rpow_mul_self (gram_nonneg X i) (by intro h; linarith)]
  ring_nf

/-- `‖W‖_{p'} = ‖X‖_p^{p-1}` for `p > 1`, `1/p + 1/p' = 1`. -/
theorem schattenNorm_dualW {p q : ℝ} (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) (X : Matrix m n ℂ) :
    schattenNorm q (dualW X ((p - 2) / 2)) = schattenNorm p X ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq : q = p / (p - 1) := by
    have h1q : 1 / q = (p - 1) / p := by
      rw [eq_sub_of_add_eq' hpq]
      field_simp
    rw [← one_div_one_div q, h1q, one_div_div]
  have hq0 : q ≠ 0 := by rw [hq]; exact div_ne_zero hp0.ne' (by linarith)
  rw [← schattenNorm_conjTranspose hq0]
  have hsum := sum_eigenvalues_of_diagonalization (isHermitian_conjTranspose_mul_self (dualW X ((p - 2) / 2))ᴴ)
    _ (eigenvectorUnitary_star_mul_self (isHermitian_conjTranspose_mul_self X))
    (by rw [conjTranspose_conjTranspose]; exact dualW_mul_conjTranspose X _) (fun x => x ^ (q / 2))
  unfold schattenNorm
  rw [hsum, ← Real.rpow_mul (sum_gram_rpow_nonneg p X)]
  have hterm : ∀ i, (gram X i ^ ((p - 2) / 2) * gram X i * gram X i ^ ((p - 2) / 2)) ^ (q / 2) =
      gram X i ^ (p / 2) := by
    intro i
    have hx := gram_nonneg X i
    rw [rpow_mul_self hx (by intro h; linarith), ← Real.rpow_add' hx (by intro h; linarith),
      ← Real.rpow_mul hx, hq]
    congr 1
    field_simp
    ring
  simp only [hterm]
  congr 1
  rw [hq]
  field_simp

/-- `‖W‖ ≤ 1` for `p = 1`, `W = dualW X (-1/2)`. -/
theorem norm_dualW_le_one (X : Matrix m n ℂ) : ‖dualW X ((1 - 2) / 2)‖ ≤ 1 := by
  set hG := isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_star_mul_self hG
  set W := dualW X ((1 - 2) / 2)
  have hc : ∀ i, ‖((gram X i ^ ((1 - 2) / 2 : ℝ) * gram X i * gram X i ^ ((1 - 2) / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    intro i
    have hx := gram_nonneg X i
    have he : ((1 - 2) / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [he, Real.rpow_neg hx, ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_eq_abs]
    rcases (Real.sqrt_nonneg (gram X i)).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hsq : gram X i = √(gram X i) * √(gram X i) := (Real.mul_self_sqrt hx).symm
      rw [hsq]
      rw [Real.sqrt_mul_self hpos.le]
      field_simp
      simp
  have hWW : ‖Wᴴ‖ * ‖Wᴴ‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, dualW_mul_conjTranspose]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_star_mul_self hU)).trans ?_
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul (norm_le_one_of_star_mul_self hU) (le_refl _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hc
  rw [← l2_opNorm_conjTranspose W]
  nlinarith [norm_nonneg Wᴴ]

/-- **Triangle inequality** for `p ≥ 1`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n ℂ) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  have hp0 : 0 < p := by linarith
  set W := dualW (A + B) ((p - 2) / 2)
  have hre := re_trace_mul_dualW hp0 (A + B)
  rw [Matrix.add_mul, trace_add, Complex.add_re] at hre
  have hsplit : schattenNorm p (A + B) ^ p ≤ ‖(A * W).trace‖ + ‖(B * W).trace‖ := by
    rw [← hre]
    exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
  have hX := schattenNorm_nonneg p (A + B)
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    have hW := norm_dualW_le_one (A + B)
    rw [Real.rpow_one] at hsplit
    refine hsplit.trans (add_le_add ?_ ?_)
    · exact (norm_trace_mul_le_one A W).trans (mul_le_of_le_one_right (schattenNorm_nonneg 1 A) hW)
    · exact (norm_trace_mul_le_one B W).trans (mul_le_of_le_one_right (schattenNorm_nonneg 1 B) hW)
  · set q := p / (p - 1)
    have hp1 : 0 < p - 1 := by linarith
    have hpq : 1 / p + 1 / q = 1 := by
      simp only [q]
      field_simp
      ring
    have hq : 1 ≤ q := by
      simp only [q]
      rw [le_div_iff₀ hp1]
      linarith
    have hWq := schattenNorm_dualW h1 hpq (A + B)
    have hbound : schattenNorm p (A + B) ^ p ≤
        (schattenNorm p A + schattenNorm p B) * schattenNorm p (A + B) ^ (p - 1) := by
      refine hsplit.trans ?_
      rw [add_mul, ← hWq]
      exact add_le_add (norm_trace_mul_le hp hq hpq A W) (norm_trace_mul_le hp hq hpq B W)
    rcases hX.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact add_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg p B)
    · have hsplitp : schattenNorm p (A + B) ^ p =
          schattenNorm p (A + B) * schattenNorm p (A + B) ^ (p - 1) := by
        rw [← Real.rpow_one_add' hX (by linarith)]
        ring_nf
      rw [hsplitp] at hbound
      exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hpos _)

end QD.SchattenInequalities
