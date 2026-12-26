module

public import QD.Proofs.M6Pole.Blocks
public import QD.Proofs.M6Pole.Level

/-!
# Lemma 10.10, Step 1: the moment counts the large eigenvalues

"By (10.8), `(2M)⁻¹ ∑_j |λ_j|¹⁶ = (Y/f)⁸`": the eigenvalues `μ_j` of `𝒟(Q)` satisfy
`∑_j μ_j¹⁶ = Tr 𝒟(Q)¹⁶ = Tr (QQ^*)⁸ + Tr (Q^*Q)⁸ = 2 ‖Q‖₁₆¹⁶` (`sum_eigen_pow_sixteen`).
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cdg_pow {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (a : n → ℝ) (k : ℕ) :
    cdg U a ^ k = cdg U fun j => a j ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact (cdg_one hU').symm
  | succ k ih =>
    rw [pow_succ, ih, cdg_mul hU]
    congr 1

lemma trace_cdg {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (a : n → ℝ) : (cdg U a).trace = ∑ j, (a j : ℂ) := by
  have h := trace_cdg_mul U a 1
  rw [Matrix.mul_one] at h
  rw [h]
  unfold hat
  rw [Matrix.mul_one, hU]
  simp

/-- `Tr H^k = ∑ μ_j^k` for Hermitian `H`. -/
lemma trace_pow_eq_sum {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (H ^ k).trace = ∑ j, ((hH.eigenvalues j ^ k : ℝ) : ℂ) := by
  conv_lhs => rw [eq_cdg_eigenvalues hH]
  rw [cdg_pow (evU_star_mul hH) (evU_mul_star hH), trace_cdg (evU_star_mul hH)]

variable {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]

/-- `Tr (Z^*Z)^k = ∑ λ_i^k` over the eigenvalues of the Gram matrix. -/
lemma trace_gram_pow (Z : Matrix l m ℂ) (k : ℕ) :
    ((Zᴴ * Z) ^ k).trace = ∑ i, ((SchattenNorm.gram Z i ^ k : ℝ) : ℂ) := by
  exact trace_pow_eq_sum (isHermitian_conjTranspose_mul_self Z) k

lemma trace_mul_self_pow_comm (Z : Matrix m m ℂ) (k : ℕ) :
    ((Z * Zᴴ) ^ (k + 1)).trace = ((Zᴴ * Z) ^ (k + 1)).trace := by
  have e : (Z * Zᴴ) ^ (k + 1) = Z * ((Zᴴ * Z) ^ k * Zᴴ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

omit [DecidableEq m] in
lemma trace_fromBlocks (A B C D : Matrix m m ℂ) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- `∑_j μ_j¹⁶ = 2 ‖Q‖₁₆¹⁶` for the eigenvalues of the dilation. -/
lemma sum_eigen_pow_sixteen {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ) :
    ∑ j, (dilation_isHermitian Q).eigenvalues j ^ 16 = 2 * schattenNorm 16 Q ^ (16 : ℕ) := by
  have h1 := trace_pow_eq_sum (dilation_isHermitian Q) 16
  have e1 : dilation Q ^ 16 = fromBlocks ((Q * Qᴴ) ^ 8) 0 0 ((Qᴴ * Q) ^ 8) := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, sq, dilation_mul_self, fromBlocks_diagonal_pow]
  rw [e1, trace_fromBlocks, trace_mul_self_pow_comm Q 7, trace_gram_pow Q 8] at h1
  have hs : schattenNorm 16 Q ^ (16 : ℕ) = ∑ i, SchattenNorm.gram Q i ^ 8 := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, SchattenNorm.schattenNorm_rpow (by norm_num)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (16 : ℝ) / 2 = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 := congrArg Complex.re h1
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re] at h2
  rw [hs, ← h2]
  ring

end QD.M6Pole
