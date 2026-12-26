module

public import QD.Defs.M1.Matrices
public import QD.Defs.M5.Linear
public import QD.Defs.Model.Semicircle
public import QD.Lib.WardIdentity
public import QD.Lib.MatrixRank
public import QD.Lib.ImaginaryTools
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Proposition 13.2: matrix facts of the final step

Positivity of the imaginary part of a resolvent, the comparison of `Im` of two resolvents through a Ward identity, and the
passage of the trace bounds to a smaller positive matrix.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.Box

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A positive matrix below a matrix supported on a diagonal projection is supported on it. -/
lemma proj_of_le {P Y Φ : Matrix n n ℂ} (hPH : Pᴴ = P) (hPP : P * P = P) (hY : Y.PosSemidef) (hΦY : (Φ - Y).PosSemidef)
    (hΦ : P * Φ * P = Φ) : P * Y * P = Y := by
  set Q : Matrix n n ℂ := 1 - P with hQ
  have hQH : Qᴴ = Q := by rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hQP : Q * P = 0 := by rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hQΦ : Q * Φ * Q = 0 := by
    rw [← hΦ]
    simp only [← Matrix.mul_assoc, hQP, Matrix.zero_mul]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have h1 : (Q * Y * Q).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Q
    rwa [hQH] at this
  have h2 : (-(Q * Y * Q)).PosSemidef := by
    have h := hΦY.conjTranspose_mul_mul_same Q
    have e : Qᴴ * (Φ - Y) * Q = -(Q * Y * Q) := by rw [hQH, Matrix.mul_sub Q, Matrix.sub_mul _ _ Q, hQΦ, zero_sub]
    rwa [e] at h
  have h3 : Q * Y * Q = 0 := le_antisymm (neg_nonneg.1 h2.nonneg) h1.nonneg
  have h4 : B * Q = 0 := by
    refine Matrix.conjTranspose_mul_self_eq_zero.1 ?_
    rw [Matrix.conjTranspose_mul, hQH, ← h3, hB]
    simp only [Matrix.mul_assoc]
  have h5 : Y * Q = 0 := by rw [hB, Matrix.mul_assoc, h4, Matrix.mul_zero]
  have h6 : Y * P = Y := by
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h5
    exact h5.symm
  have h7 : P * Y = Y := by
    have := congrArg Matrix.conjTranspose h6
    rwa [Matrix.conjTranspose_mul, hPH, hY.isHermitian.eq] at this
  rw [h7, h6]

omit [DecidableEq n] in
/-- The trace of a product of two positive matrices is nonnegative. -/
lemma trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.1 h).1

omit [DecidableEq n] in
/-- `Tr Y² ≤ Tr Y₀²` for `0 ⪯ Y ⪯ Y₀`. -/
lemma trace_sq_mono {Y Y₀ : Matrix n n ℂ} (hY : Y.PosSemidef) (hY₀ : Y₀.PosSemidef) (h : (Y₀ - Y).PosSemidef) :
    (Y * Y).trace.re ≤ (Y₀ * Y₀).trace.re := by
  have h1 := trace_mul_nonneg h hY₀
  have h2 := trace_mul_nonneg hY h
  have e : Y₀ * Y₀ - Y * Y = (Y₀ - Y) * Y₀ + Y * (Y₀ - Y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have := congrArg (fun A : Matrix n n ℂ => A.trace.re) e
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at this
  linarith

/-- The norm is monotone on positive matrices. -/
lemma norm_le_of_psd_le {A B : Matrix n n ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.2 h) hA.nonneg

/-- `Gᴴ A^*A G ⪯ ‖A‖² G^*G` in the form `(A G)^*(A G)`. -/
lemma conj_mul_le (A G : Matrix n n ℂ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    (A * G)ᴴ * (A * G) ≤ ((a ^ 2 : ℝ) : ℂ) • (Gᴴ * G) := by
  have h1 : star A * A ≤ algebraMap ℝ (Matrix n n ℂ) (a ^ 2) := by
    have h : star A * A ≤ algebraMap ℝ (Matrix n n ℂ) ‖star A * A‖ :=
      IsSelfAdjoint.le_algebraMap_norm_self (star A * A) (IsSelfAdjoint.star_mul_self A)
    rw [CStarRing.norm_star_mul_self, ← pow_two] at h
    refine h.trans ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) zero_le_one
  have h2 := star_left_conjugate_le_conjugate h1 G
  have e : star G * algebraMap ℝ (Matrix n n ℂ) (a ^ 2) * G = ((a ^ 2 : ℝ) : ℂ) • (Gᴴ * G) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.star_eq_conjTranspose,
      Complex.coe_smul]
  rw [e] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] in
lemma matImPart_sub (A B : Matrix n n ℂ) : matImPart (A - B) = matImPart A - matImPart B := by
  rw [matImPart, matImPart, matImPart, Matrix.conjTranspose_sub, ← smul_sub]
  congr 1
  abel

omit [Fintype n] [DecidableEq n] in
lemma matImPart_smul_real (c : ℝ) (A : Matrix n n ℂ) : matImPart ((c : ℂ) • A) = (c : ℂ) • matImPart A := by
  rw [matImPart, matImPart, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_comm]

/-- `rank (Im A) ≤ 2 rank A`. -/
lemma rank_matImPart_le (A : Matrix n n ℂ) : (matImPart A).rank ≤ 2 * A.rank := by
  have h1 : (matImPart A).rank ≤ (A - Aᴴ).rank := by
    rw [matImPart, Matrix.smul_eq_diagonal_mul]
    exact Matrix.rank_mul_le_right _ _
  have h2 : (A - Aᴴ).rank ≤ A.rank + Aᴴ.rank := by
    have hneg : (-Aᴴ).rank ≤ Aᴴ.rank := by
      have e : -Aᴴ = Aᴴ * (-1 : Matrix n n ℂ) := by rw [Matrix.mul_neg, Matrix.mul_one]
      rw [e]
      exact Matrix.rank_mul_le_left _ _
    rw [sub_eq_add_neg]
    exact (QD.Lib.MatrixRank.rank_add_le _ _).trans (Nat.add_le_add_left hneg _)
  rw [Matrix.rank_conjTranspose] at h2
  omega

end QD.Box
