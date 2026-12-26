module

public import QD.Statements.Background.CauchyBinet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sums of squared maximal minors, through Cauchy–Binet

For `X : Matrix m (Fin k) ℂ`, `gramSum X = ∑_{f : Fin k ↪ m} |det X_{f,·}|²`. Cauchy–Binet (taken as a hypothesis) gives
`gramSum X = k! det(Xᴴ X)`, hence `gramSum` depends only on the Gram matrix `Xᴴ X`, equals `k!` on isometries, and satisfies the
Cauchy–Schwarz bound `(k! |det(Xᴴ Y)|)² ≤ gramSum X · gramSum Y`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.ExteriorPowerFormula

variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {k : ℕ}

/-- The sum of the squared moduli of the maximal minors of `X`, over all injective choices of rows. -/
noncomputable def gramSum (X : Matrix m (Fin k) ℂ) : ℝ :=
  ∑ f : Fin k ↪ m, ‖(X.submatrix f id).det‖ ^ 2

omit [DecidableEq m] in
lemma gramSum_def (X : Matrix m (Fin k) ℂ) : gramSum X = ∑ f : Fin k ↪ m, ‖(X.submatrix f id).det‖ ^ 2 := by
  rw [gramSum]

/-- Cauchy–Binet for `Xᴴ Y`. -/
lemma sum_star_det_mul_det (hCB : QD.CauchyBinet.Stmt) (X Y : Matrix m (Fin k) ℂ) :
    ∑ f : Fin k ↪ m, star (X.submatrix f id).det * (Y.submatrix f id).det = (k.factorial : ℂ) * (Xᴴ * Y).det := by
  have h := hCB ℂ (Fin k) m Xᴴ Y
  simp only [Fintype.card_fin] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_submatrix]

lemma gramSum_coe (hCB : QD.CauchyBinet.Stmt) (X : Matrix m (Fin k) ℂ) :
    (gramSum X : ℂ) = (k.factorial : ℂ) * (Xᴴ * X).det := by
  rw [← sum_star_det_mul_det hCB, gramSum]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Complex.conj_mul']
  rfl

/-- `gramSum` depends only on the Gram matrix. -/
lemma gramSum_eq_of_gram (hCB : QD.CauchyBinet.Stmt) {X : Matrix m (Fin k) ℂ} {Y : Matrix m' (Fin k) ℂ}
    (h : Xᴴ * X = Yᴴ * Y) : gramSum X = gramSum Y := by
  have h' : (gramSum X : ℂ) = gramSum Y := by rw [gramSum_coe hCB, gramSum_coe hCB, h]
  exact_mod_cast h'

lemma gramSum_of_isometry (hCB : QD.CauchyBinet.Stmt) {X : Matrix m (Fin k) ℂ} (h : Xᴴ * X = 1) :
    gramSum X = k.factorial := by
  have h' : (gramSum X : ℂ) = (k.factorial : ℝ) := by rw [gramSum_coe hCB, h]; simp
  exact_mod_cast h'

/-- Cauchy–Schwarz for the Cauchy–Binet expansion of `det(Xᴴ Y)`. -/
lemma sq_factorial_mul_norm_det_le (hCB : QD.CauchyBinet.Stmt) (X Y : Matrix m (Fin k) ℂ) :
    ((k.factorial : ℝ) * ‖(Xᴴ * Y).det‖) ^ 2 ≤ gramSum X * gramSum Y := by
  have h1 : (k.factorial : ℝ) * ‖(Xᴴ * Y).det‖ ≤
      ∑ f : Fin k ↪ m, ‖(X.submatrix f id).det‖ * ‖(Y.submatrix f id).det‖ := by
    have h := congrArg norm (sum_star_det_mul_det hCB X Y)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [← h]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_))
    rw [norm_mul, norm_star]
  have h0 : 0 ≤ (k.factorial : ℝ) * ‖(Xᴴ * Y).det‖ := by positivity
  calc ((k.factorial : ℝ) * ‖(Xᴴ * Y).det‖) ^ 2
      ≤ (∑ f : Fin k ↪ m, ‖(X.submatrix f id).det‖ * ‖(Y.submatrix f id).det‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ gramSum X * gramSum Y := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Left multiplication by a real diagonal matrix weights each squared minor by the product of the squared weights. -/
lemma gramSum_diagonal_mul (d : m → ℝ) (W : Matrix m (Fin k) ℂ) :
    gramSum (Matrix.diagonal (fun i => (d i : ℂ)) * W) =
      ∑ f : Fin k ↪ m, (∏ i, d (f i) ^ 2) * ‖(W.submatrix f id).det‖ ^ 2 := by
  refine Finset.sum_congr rfl fun f _ => ?_
  have hsub : (Matrix.diagonal (fun i => (d i : ℂ)) * W).submatrix f id =
      Matrix.diagonal (fun i => (d (f i) : ℂ)) * W.submatrix f id := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QD.ExteriorPowerFormula
