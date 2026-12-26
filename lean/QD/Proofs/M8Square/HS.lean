module

public import QD.Lib.Approx
public import QD.Lib.SchattenNorm

/-!
# Lemma 13.10: Hilbert–Schmidt inequalities

The finite-dimensional forms of the Schatten-4 Hölder inequalities used at the proof of Lemma 13.10: trace
Cauchy–Schwarz, the
sandwich bound `‖A K B‖₂² ≤ ‖K‖² ‖AᴴA‖₂ ‖BBᴴ‖₂` and monotonicity of `‖·‖₂` on positive semidefinite matrices.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

variable {m n : Type*} [Fintype m] [Fintype n]

lemma hs_sq_eq_trace (Z : Matrix m n ℂ) : hsNorm Z ^ 2 = (Zᴴ * Z).trace.re := by
  have h : (Zᴴ * Z).trace = ((∑ j, ∑ i, ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  rw [QD.Lib.Approx.hsNorm_sq_eq_sum, h, Complex.ofReal_re, Finset.sum_comm]

lemma hs_conjTranspose (Z : Matrix m n ℂ) : hsNorm Zᴴ = hsNorm Z := by
  unfold hsNorm
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

lemma hs_smul (c : ℂ) (Z : Matrix m n ℂ) : hsNorm (c • Z) = ‖c‖ * hsNorm Z := by
  unfold hsNorm
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Trace Cauchy–Schwarz. -/
lemma norm_trace_mul_le_hs (A : Matrix m n ℂ) (B : Matrix n m ℂ) : ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have h1 : ‖(A * B).trace‖ ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
  unfold hsNorm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]

lemma hs_gram_comm (A : Matrix m n ℂ) : hsNorm (Aᴴ * A) = hsNorm (A * Aᴴ) := by
  have h : hsNorm (Aᴴ * A) ^ 2 = hsNorm (A * Aᴴ) ^ 2 := by
    rw [hs_sq_eq_trace, hs_sq_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Aᴴ, Matrix.trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  have h1 : 0 ≤ hsNorm (Aᴴ * A) := Real.sqrt_nonneg _
  have h2 : 0 ≤ hsNorm (A * Aᴴ) := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ h1 h2).1 h

variable [DecidableEq n]

/-- `‖A K B‖₂² ≤ ‖K‖² ‖AᴴA‖₂ ‖BBᴴ‖₂` (Schatten–Hölder with exponents `4, ∞, 4`). -/
lemma hs_sandwich_sq (A K B : Matrix n n ℂ) :
    hsNorm (A * K * B) ^ 2 ≤ ‖K‖ ^ 2 * hsNorm (Aᴴ * A) * hsNorm (B * Bᴴ) := by
  have e : ((A * K * B)ᴴ * (A * K * B)).trace = ((Kᴴ * (Aᴴ * A)) * (K * (B * Bᴴ))).trace := by
    have e1 : (A * K * B)ᴴ * (A * K * B) = Bᴴ * (Kᴴ * (Aᴴ * A) * K * B) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hs_sq_eq_trace, e]
  refine (Complex.re_le_norm _).trans ((norm_trace_mul_le_hs _ _).trans ?_)
  have h1 := QD.Lib.Approx.hs_mul_le_left Kᴴ (Aᴴ * A)
  have h2 := QD.Lib.Approx.hs_mul_le_left K (B * Bᴴ)
  rw [Matrix.l2_opNorm_conjTranspose] at h1
  refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-- `‖A K Aᴴ‖₂ ≤ ‖K‖ ‖A Aᴴ‖₂`. -/
lemma hs_conj_le (A K : Matrix n n ℂ) : hsNorm (A * K * Aᴴ) ≤ ‖K‖ * hsNorm (A * Aᴴ) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  refine (hs_sandwich_sq A K Aᴴ).trans_eq ?_
  rw [Matrix.conjTranspose_conjTranspose, hs_gram_comm]
  ring

lemma re_trace_mul_nonneg {X Z : Matrix n n ℂ} (hX : X.PosSemidef) (hZ : Z.PosSemidef) : 0 ≤ (X * Z).trace.re := by
  obtain ⟨B, rfl⟩ := QD.Lib.SchattenNorm.exists_eq_conjTranspose_mul_self hX
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact (Complex.le_def.1 (hZ.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- `‖X‖₂ ≤ ‖Y‖₂` for `0 ⪯ X ⪯ Y`. -/
lemma hs_le_of_posSemidef_sub {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hXY : (Y - X).PosSemidef) :
    hsNorm X ≤ hsNorm Y := by
  have h1 : hsNorm X ^ 2 ≤ (X * Y).trace.re := by
    have h := re_trace_mul_nonneg hX hXY
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
    rw [hs_sq_eq_trace, hX.isHermitian.eq]
    linarith
  have h2 : (X * Y).trace.re ≤ hsNorm X * hsNorm Y := (Complex.re_le_norm _).trans (norm_trace_mul_le_hs X Y)
  have h3 := h1.trans h2
  rw [sq] at h3
  rcases (show 0 ≤ hsNorm X from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_left h3 h0

end QD.M8Square
