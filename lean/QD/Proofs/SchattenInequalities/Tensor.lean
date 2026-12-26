module

public import QD.Lib.SchattenNorm


/-!
# Tensor powers multiply Schatten norms

`tensorPow X q`, the `q`-fold Kronecker power of `X : Matrix m n ℂ` on the index types `Fin q → m`, `Fin q → n`, is
multiplicative and commutes with `ᴴ`, and `‖X^{⊗q}‖_p = ‖X‖_p ^ q` (`schattenNorm_tensorPow`). With
`le_of_forall_pow_le_mul_pow` (if `a ^ q ≤ C b ^ q` for every `q` then `a ≤ b`) this removes constant factors from
inequalities that are stable under tensor powers.

Adapted from the section "Tensor amplification of singular norms" of `HCPoly/Entry/Analysis/SingularValueTheory.lean` and from
`le_of_all_pow_le_mul_pow` of `HCPoly/Entry/Analysis/SchattenHolderInequalities.lean` (repository
`scottnarmstrong/HighContrastHomogenization`; real square matrices there, complex rectangular here).
-/

@[expose] public section

open Matrix

namespace QD.SchattenInequalities

open QD.Lib.SchattenNorm

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `q`-fold tensor (Kronecker) power of a matrix. -/
def tensorPow (X : Matrix m n ℂ) (q : ℕ) : Matrix (Fin q → m) (Fin q → n) ℂ :=
  Matrix.of fun i j => ∏ k, X (i k) (j k)

omit [Fintype l] [Fintype n] [DecidableEq n] in
theorem tensorPow_mul (A : Matrix l m ℂ) (B : Matrix m n ℂ) (q : ℕ) :
    tensorPow (A * B) q = tensorPow A q * tensorPow B q := by
  ext i j
  simp only [tensorPow, of_apply, mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun k a => A (i k) a * B a (j k))

omit [Fintype m] [Fintype n] [DecidableEq n] in
theorem tensorPow_conjTranspose (X : Matrix m n ℂ) (q : ℕ) : (tensorPow X q)ᴴ = tensorPow Xᴴ q := by
  ext i j
  simp only [tensorPow, conjTranspose_apply, of_apply, star_prod]

omit [Fintype n] in
theorem tensorPow_diagonal (d : n → ℂ) (q : ℕ) :
    tensorPow (diagonal d) q = diagonal (fun i => ∏ k, d (i k)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp only [tensorPow, of_apply, diagonal_apply_eq]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (diagonal_apply_ne _ hk)

omit [Fintype n] in
theorem tensorPow_one (q : ℕ) : tensorPow (1 : Matrix n n ℂ) q = 1 := by
  rw [← diagonal_one, tensorPow_diagonal]
  simp only [Finset.prod_const_one, diagonal_one]

/-- `‖X^{⊗q}‖_p = ‖X‖_p ^ q`. -/
theorem schattenNorm_tensorPow (p : ℝ) (X : Matrix m n ℂ) (q : ℕ) :
    schattenNorm p (tensorPow X q) = schattenNorm p X ^ q := by
  set hG := isHermitian_conjTranspose_mul_self X
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := eigenvectorUnitary_star_mul_self hG
  have hTU : (tensorPow U q)ᴴ * tensorPow U q = 1 := by
    rw [tensorPow_conjTranspose, ← tensorPow_mul, hU, tensorPow_one]
  have hgram : (tensorPow X q)ᴴ * tensorPow X q =
      tensorPow U q * diagonal (fun i => ((∏ k, gram X (i k) : ℝ) : ℂ)) * (tensorPow U q)ᴴ := by
    rw [tensorPow_conjTranspose, ← tensorPow_mul, eq_eigenvectorUnitary_mul hG, tensorPow_mul, tensorPow_mul,
      tensorPow_diagonal, tensorPow_conjTranspose]
    simp only [Complex.ofReal_prod]
    rfl
  have hsum := sum_eigenvalues_of_diagonalization (isHermitian_conjTranspose_mul_self (tensorPow X q))
    (fun i => ∏ k, gram X (i k)) hTU hgram (fun x => x ^ (p / 2))
  unfold schattenNorm
  rw [hsum]
  rw [Finset.sum_congr rfl fun i _ => (Real.finsetProd_rpow Finset.univ (fun k => gram X (i k))
    (fun k _ => gram_nonneg X (i k)) (p / 2)).symm, ← Fintype.sum_pow (fun j => gram X j ^ (p / 2)) q, Real.rpow_pow_comm (sum_gram_rpow_nonneg p X)]

/-- If `a ^ q ≤ C b ^ q` for every `q`, then `a ≤ b`. -/
theorem le_of_forall_pow_le_mul_pow {a b C : ℝ} (hb : 0 ≤ b) (h : ∀ q : ℕ, a ^ q ≤ C * b ^ q) : a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  rcases hb.eq_or_lt with hb0 | hbpos
  · have h1 := h 1
    have h0 := h 0
    rw [← hb0] at h1
    simp only [pow_one, mul_zero] at h1
    linarith
  · have hratio : 1 < a / b := (one_lt_div hbpos).mpr hba
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt C hratio
    have hbq : 0 < b ^ q := pow_pos hbpos q
    have hlt : C * b ^ q < a ^ q := by
      have := mul_lt_mul_of_pos_right hq hbq
      rwa [div_pow, div_mul_cancel₀ _ hbq.ne'] at this
    exact absurd (h q) (not_le.mpr hlt)

end QD.SchattenInequalities
