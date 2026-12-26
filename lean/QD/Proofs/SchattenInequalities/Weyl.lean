module

public import QD.Lib.SchattenNorm


/-!
# Weyl's product inequality, the ideal property, the operator norm and the trace

From the two approximation bounds of `SingularValues`:

* `sv_mul_add_le`: `s_{i+j}(AB) ≤ s_i(A) s_j(B)` (Weyl);
* `sv_mul_le_left`, `sv_mul_le_right`: `s_i(AZ) ≤ ‖A‖ s_i(Z)` and `s_i(ZB) ≤ s_i(Z) ‖B‖`;
* `norm_le_sv_zero`: `‖Z‖ ≤ s_0(Z)`;
* `norm_trace_le_sum_sqrt_gram`: `|Tr X| ≤ ∑ᵢ s_i(X)`, read with the eigenvalues of `X^* X`.

The trace bound is adapted from `abs_trace_le_sum_singularValues` of `HCPoly/Entry/Analysis/SingularValueTheory.lean`
(repository `scottnarmstrong/HighContrastHomogenization`; real there, complex here).
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype l] [DecidableEq m] [DecidableEq n] in
theorem rank_add_le (X Y : Matrix l m ℂ) : (X + Y).rank ≤ X.rank + Y.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le X.mulVecLin Y.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype l] [DecidableEq m] [DecidableEq n] in
theorem eq_zero_of_rank_le_zero {R : Matrix l m ℂ} (h : R.rank ≤ 0) : R = 0 := by
  classical
  have hr : LinearMap.range R.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h)
  have h0 : R.mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
  ext i j
  have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, mulVec_single_one] using this

/-- **Weyl's inequality** `s_{i+j}(AB) ≤ s_i(A) s_j(B)`. -/
theorem sv_mul_add_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) (i j : ℕ) :
    sv (A * B) (i + j) ≤ sv A i * sv B j := by
  obtain ⟨RA, hRA, hA⟩ := exists_rank_le_norm_sub_le A i
  obtain ⟨RB, hRB, hB⟩ := exists_rank_le_norm_sub_le B j
  have hrank : (A * B - (A - RA) * (B - RB)).rank ≤ i + j := by
    have he : A * B - (A - RA) * (B - RB) = RA * B + (A - RA) * RB := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [he]
    exact (rank_add_le _ _).trans (add_le_add ((rank_mul_le_left _ _).trans hRA) ((rank_mul_le_right _ _).trans hRB))
  refine (sv_le_norm_sub (A * B) _ hrank).trans ?_
  rw [sub_sub_cancel]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul hA hB (norm_nonneg _) (sv_nonneg A i))

/-- The left ideal property of singular values: `s_i(AZ) ≤ ‖A‖ s_i(Z)`. -/
theorem sv_mul_le_left (A : Matrix l m ℂ) (Z : Matrix m n ℂ) (i : ℕ) : sv (A * Z) i ≤ ‖A‖ * sv Z i := by
  obtain ⟨R, hR, hZ⟩ := exists_rank_le_norm_sub_le Z i
  refine (sv_le_norm_sub (A * Z) (A * R) ((rank_mul_le_right _ _).trans hR)).trans ?_
  rw [← Matrix.mul_sub]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))

/-- The right ideal property of singular values: `s_i(ZB) ≤ s_i(Z) ‖B‖`. -/
theorem sv_mul_le_right (Z : Matrix l m ℂ) (B : Matrix m n ℂ) (i : ℕ) : sv (Z * B) i ≤ sv Z i * ‖B‖ := by
  obtain ⟨R, hR, hZ⟩ := exists_rank_le_norm_sub_le Z i
  refine (sv_le_norm_sub (Z * B) (R * B) ((rank_mul_le_left _ _).trans hR)).trans ?_
  rw [← Matrix.sub_mul]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))

omit [DecidableEq m] in
/-- The operator norm is the largest singular value (one inequality). -/
theorem norm_le_sv_zero (Z : Matrix m n ℂ) : ‖Z‖ ≤ sv Z 0 := by
  obtain ⟨R, hR, hZ⟩ := exists_rank_le_norm_sub_le Z 0
  rwa [eq_zero_of_rank_le_zero hR, sub_zero] at hZ

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem conjTranspose_mul_self_apply_self (B : Matrix m n ℂ) (i : n) :
    (Bᴴ * B) i i = ((∑ j, ‖B j i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [mul_apply, conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun j _ => by rw [RCLike.star_def, RCLike.conj_mul]; rfl

omit [DecidableEq m] in
/-- `|Tr X| ≤ ∑ᵢ √λᵢ(X^* X)`. -/
theorem norm_trace_le_sum_sqrt_gram (X : Matrix n n ℂ) : ‖X.trace‖ ≤ ∑ i, √(gram X i) := by
  set hG := isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_star_mul_self hG
  have hU' : U * Uᴴ = 1 := eigenvectorUnitary_mul_star_self hG
  have htr : (Uᴴ * (X * U)).trace = X.trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, hU', Matrix.one_mul]
  rw [← htr, trace]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hcol : ∑ j, ‖U j i‖ ^ 2 = 1 := by
    have h := conjTranspose_mul_self_apply_self U i
    rw [hU, one_apply_eq] at h
    exact_mod_cast h.symm
  have hcolX : ∑ j, ‖(X * U) j i‖ ^ 2 = gram X i := by
    have h := conjTranspose_mul_self_apply_self (X * U) i
    rw [gram_diag, diagonal_apply_eq] at h
    exact_mod_cast h.symm
  rw [diag_apply, mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖U j i‖) (fun j => ‖(X * U) j i‖)
  rw [hcol, hcolX, Real.sqrt_one, one_mul] at hcs
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hcs
  rw [norm_mul, conjTranspose_apply, norm_star]

end QD.SchattenInequalities
