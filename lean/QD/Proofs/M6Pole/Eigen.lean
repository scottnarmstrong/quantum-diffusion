module

public import QD.Lib.Eigenbasis
public import QD.Lib.SchattenNorm
public import QD.Lib.Walk
public import QD.Lib.EigenNorm

/-!
# Lemma 10.10, Step 1: traces in an eigenbasis

For a unitary `U` and real weights, `R_a = U diag(a) U^*`. The traces of Step 1 become sums over the eigenbasis:
`Tr(R_a X) = ∑_j a_j X̂_jj` and, for Hermitian `A`, `Tr(R_a A R_b A) = ∑_{j,k} a_j b_k |Â_jk|²`, with `X̂ = U^* X U`.
The resolvent of a Hermitian `K = U diag(μ) U^*` at `λ > μ` is `R_r`, `r_j = (λ - μ_j)⁻¹`, and `|μ_j| ≤ ‖K‖`.
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M6Pole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The coordinates `U^* X U` in the basis of the columns of `U`. -/
def hat (U X : Matrix n n ℂ) : Matrix n n ℂ := Uᴴ * X * U

/-- `U diag(a) U^*`. -/
noncomputable def cdg (U : Matrix n n ℂ) (a : n → ℝ) : Matrix n n ℂ := U * dg a * Uᴴ

lemma cdg_mul {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (a b : n → ℝ) :
    cdg U a * cdg U b = cdg U fun k => a k * b k := by
  unfold cdg
  rw [← dg_mul]
  calc U * dg a * Uᴴ * (U * dg b * Uᴴ) = U * dg a * (Uᴴ * U) * dg b * Uᴴ := by noncomm_ring
    _ = U * (dg a * dg b) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U]

lemma cdg_one {U : Matrix n n ℂ} (hU' : U * Uᴴ = 1) : cdg U (fun _ => 1) = 1 := by
  unfold cdg
  rw [dg_one, Matrix.mul_one, hU']

lemma trace_dg_mul (a : n → ℝ) (Y : Matrix n n ℂ) : (dg a * Y).trace = ∑ j, (a j : ℂ) * Y j j := by
  simp [Matrix.trace, dg, Matrix.diagonal_mul]

/-- `Tr(U diag(a) U^* X) = ∑_j a_j X̂_jj`. -/
lemma trace_cdg_mul (U : Matrix n n ℂ) (a : n → ℝ) (X : Matrix n n ℂ) :
    (cdg U a * X).trace = ∑ j, (a j : ℂ) * hat U X j j := by
  unfold cdg hat
  rw [show U * dg a * Uᴴ * X = U * (dg a * Uᴴ * X) by noncomm_ring, Matrix.trace_mul_comm,
    show dg a * Uᴴ * X * U = dg a * (Uᴴ * X * U) by noncomm_ring, trace_dg_mul]

omit [DecidableEq n] in
lemma hat_isHermitian (U : Matrix n n ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) : (hat U A).IsHermitian := by
  unfold hat Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq,
    Matrix.mul_assoc]

/-- `Tr(R_a A R_b A) = ∑_{j,k} a_j b_k |Â_jk|²` for Hermitian `A`. -/
lemma trace_cdg_sandwich (U : Matrix n n ℂ) (a b : n → ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (cdg U a * A * cdg U b * A).trace = ∑ j, ∑ k, ((a j * b k * ‖hat U A j k‖ ^ 2 : ℝ) : ℂ) := by
  have e : cdg U a * A * cdg U b * A = U * (dg a * hat U A * dg b * Uᴴ * A) := by
    unfold cdg hat
    noncomm_ring
  have e2 : dg a * hat U A * dg b * Uᴴ * A * U = dg a * hat U A * dg b * hat U A := by
    unfold hat
    noncomm_ring
  rw [e, Matrix.trace_mul_comm, e2]
  have hH := hat_isHermitian U hA
  have hjk : ∀ j k, (dg a * hat U A * dg b) j k = (a j : ℂ) * hat U A j k * (b k : ℂ) := fun j k => by
    simp [dg, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := dg a * hat U A * dg b), hjk]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hkj : hat U A k j = (starRingEnd ℂ) (hat U A j k) := (hH.apply k j).symm
  rw [hkj, show (a j : ℂ) * hat U A j k * (b k : ℂ) * (starRingEnd ℂ) (hat U A j k) =
      (a j : ℂ) * (b k : ℂ) * (hat U A j k * (starRingEnd ℂ) (hat U A j k)) by ring, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma norm_hat_le {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (X : Matrix n n ℂ) :
    ‖hat U X‖ ≤ ‖X‖ := by
  unfold hat
  refine (SchattenNorm.norm_mul_le_of_star_mul_self _ hU).trans ?_
  have hs : ‖Uᴴ‖ ≤ 1 := SchattenNorm.norm_le_one_of_star_mul_self (by rw [Matrix.conjTranspose_conjTranspose, hU'])
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hs)

section Hermitian

variable {K : Matrix n n ℂ} (hK : K.IsHermitian)

/-- The eigenvector unitary as a matrix. -/
noncomputable abbrev evU : Matrix n n ℂ := (hK.eigenvectorUnitary : Matrix n n ℂ)

lemma evU_star_mul : (evU hK)ᴴ * evU hK = 1 := SchattenNorm.eigenvectorUnitary_star_mul_self hK

lemma evU_mul_star : evU hK * (evU hK)ᴴ = 1 := SchattenNorm.eigenvectorUnitary_mul_star_self hK

lemma eq_cdg_eigenvalues : K = cdg (evU hK) hK.eigenvalues := SchattenNorm.eq_eigenvectorUnitary_mul hK

lemma hat_self : hat (evU hK) K = dg hK.eigenvalues := SchattenNorm.star_mul_mul_eigenvectorUnitary hK

lemma eigenvalue_lt {lam : ℝ} (h : ‖K‖ < lam) (j : n) : hK.eigenvalues j < lam :=
  lt_of_le_of_lt ((le_abs_self _).trans (QD.Lib.EigenNorm.abs_eigenvalue_le hK j)) h

/-- `λ - K = U diag(λ - μ) U^*`. -/
lemma sub_eq_cdg (lam : ℝ) :
    (lam : ℂ) • (1 : Matrix n n ℂ) - K = cdg (evU hK) fun j => lam - hK.eigenvalues j := by
  have hd : dg (fun j => lam - hK.eigenvalues j) = (lam : ℂ) • (1 : Matrix n n ℂ) - dg hK.eigenvalues := by
    ext i k
    by_cases hik : i = k
    · subst hik
      simp [dg]
    · simp [dg, Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
  conv_lhs => rw [eq_cdg_eigenvalues hK]
  unfold cdg
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, evU_mul_star]

/-- **The resolvent at the level** in the eigenbasis, `r_j = (λ - μ_j)⁻¹`. -/
lemma inv_sub_eq_cdg {lam : ℝ} (h : ‖K‖ < lam) :
    ((lam : ℂ) • (1 : Matrix n n ℂ) - K)⁻¹ = cdg (evU hK) (fun j => (lam - hK.eigenvalues j)⁻¹) ∧
      IsUnit ((lam : ℂ) • (1 : Matrix n n ℂ) - K) := by
  have hm : ((lam : ℂ) • (1 : Matrix n n ℂ) - K) * cdg (evU hK) (fun j => (lam - hK.eigenvalues j)⁻¹) = 1 := by
    rw [sub_eq_cdg, cdg_mul (evU_star_mul hK), ← cdg_one (evU_mul_star hK)]
    congr 1
    funext j
    exact mul_inv_cancel₀ (sub_pos.2 (eigenvalue_lt hK h j)).ne'
  exact ⟨Matrix.inv_eq_right_inv hm, (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hm)⟩

end Hermitian

end QD.M6Pole
