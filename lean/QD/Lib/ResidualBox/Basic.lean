module

public import QD.Defs.M3.Drift
public import QD.Lib.MatrixNorms
public import QD.Lib.SiteTrace
public import QD.Lib.NormSq
public import QD.Lib.Schur
public import QD.Lib.Approx

/-!
# Library: Basic matrix facts for Lemma 7.8

Rows of a matrix against its operator norm, the Cauchy–Schwarz inequality for a trace, and the pairing of `𝒳(P, Q)` with two
site vectors as a trace.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.ResidualBox

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matOpNorm_eq (A : Matrix n n ℂ) : matOpNorm A = ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  rfl

/-- A row of a product. -/
lemma sum_mul_row_sq_le (A B : Matrix n n ℂ) (i : n) :
    ∑ q, ‖(A * B) i q‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑ t, ‖A i t‖ ^ 2 := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le Bᴴ (star (A i))
  have e1 : ∀ q, ‖(Bᴴ *ᵥ star (A i)) q‖ = ‖(A * B) i q‖ := by
    intro q
    have : (Bᴴ *ᵥ star (A i)) q = star ((A * B) i q) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
        Pi.star_apply]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [this, norm_star]
  simpa only [e1, Pi.star_apply, norm_star, Matrix.l2_opNorm_conjTranspose] using h

/-- A column of a product. -/
lemma sum_mul_col_sq_le (A B : Matrix n n ℂ) (j : n) :
    ∑ q, ‖(A * B) q j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ t, ‖B t j‖ ^ 2 := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A (fun t => B t j)
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

/-- The squared Hilbert–Schmidt norm of a product, with the right factor in operator norm. -/
lemma hs_mul_right_le (A B : Matrix n n ℂ) :
    ∑ p, ∑ q, ‖(A * B) p q‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑ p, ∑ t, ‖A p t‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => sum_mul_row_sq_le A B p

/-- The squared Hilbert–Schmidt norm of a product, with the left factor in operator norm. -/
lemma hs_mul_left_le (A B : Matrix n n ℂ) :
    ∑ p, ∑ q, ‖(A * B) p q‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ p, ∑ t, ‖B p t‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p t => ‖B p t‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => sum_mul_col_sq_le A B q

omit [DecidableEq n] in
/-- The Hilbert–Schmidt norm of the adjoint. -/
lemma hs_conjTranspose (A : Matrix n n ℂ) : ∑ p, ∑ q, ‖Aᴴ p q‖ ^ 2 = ∑ p, ∑ q, ‖A p q‖ ^ 2 := by
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- The Cauchy–Schwarz inequality for the trace of a product. -/
lemma norm_trace_mul_le (X Y : Matrix n n ℂ) :
    ‖(X * Y).trace‖ ≤ √(∑ i, ∑ j, ‖X i j‖ ^ 2) * √(∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
  have e : (X * Y).trace = ∑ p : n × n, X p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hY : ∑ i, ∑ j, ‖Y i j‖ ^ 2 = ∑ p : n × n, ‖Y p.2 p.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hX : ∑ i, ∑ j, ‖X i j‖ ^ 2 = ∑ p : n × n, ‖X p.1 p.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [e, hY, hX]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [DecidableEq n] in
/-- The Euclidean norm of a vector by duality. -/
lemma sqrt_euclidNormSq_le_of_dot (v : n → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u : n → ℂ, ‖u ⬝ᵥ v‖ ≤ K * √(M3.euclidNormSq u)) : √(M3.euclidNormSq v) ≤ K := by
  set N := M3.euclidNormSq v with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : star v ⬝ᵥ v = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hN, M3.euclidNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hs : M3.euclidNormSq (star v) = N := by
    simp only [M3.euclidNormSq, Pi.star_apply, norm_star, hN]
  have h1 := h (star v)
  rw [e, hs, Complex.norm_real, Real.norm_of_nonneg hN0] at h1
  rcases eq_or_lt_of_le hN0 with h0 | h0
  · rw [← h0, Real.sqrt_zero]
    exact hK
  · have hs0 : 0 < √N := Real.sqrt_pos.2 h0
    refine le_of_mul_le_mul_right ?_ hs0
    rw [Real.mul_self_sqrt hN0]
    exact h1

end General

section Orbital

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The rows at a site against `‖Pₓ Z‖`. -/
lemma sum_site_row_sq_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ∑ a : Fin M, ∑ q, ‖Z (x, a) q‖ ^ 2 ≤ M * ‖siteProj M x * Z‖ ^ 2 := by
  have e : ∀ a q, (siteProj M x * Z) (x, a) q = Z (x, a) q := by
    intro a q
    simp [siteProj, Matrix.diagonal_mul]
  calc ∑ a : Fin M, ∑ q, ‖Z (x, a) q‖ ^ 2 = ∑ a : Fin M, ∑ q, ‖(siteProj M x * Z) (x, a) q‖ ^ 2 := by
        simp only [e]
    _ ≤ ∑ _a : Fin M, ‖siteProj M x * Z‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => QD.Lib.Approx.sum_norm_sq_row_le _ _
    _ = M * ‖siteProj M x * Z‖ ^ 2 := by simp

/-- The columns at a site against `‖Z Pₓ‖`. -/
lemma sum_site_col_sq_le (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ∑ a : Fin M, ∑ q, ‖Z q (x, a)‖ ^ 2 ≤ M * ‖Z * siteProj M x‖ ^ 2 := by
  have e : ∀ a q, (Z * siteProj M x) q (x, a) = Z q (x, a) := by
    intro a q
    simp [siteProj, Matrix.mul_diagonal]
  calc ∑ a : Fin M, ∑ q, ‖Z q (x, a)‖ ^ 2 = ∑ a : Fin M, ∑ q, ‖(Z * siteProj M x) q (x, a)‖ ^ 2 := by
        simp only [e]
    _ ≤ ∑ _a : Fin M, ‖Z * siteProj M x‖ ^ 2 := Finset.sum_le_sum fun a _ => Lib.NormSq.sum_norm_sq_col_le _ _
    _ = M * ‖Z * siteProj M x‖ ^ 2 := by simp

/-- The pairing `uᵗ 𝒳(P, Q) f = M⁻¹ Tr(diag(u) P diag(f) Q)`. -/
lemma dot_twoRes_mulVec (u f : σ → ℂ) (P Q : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    u ⬝ᵥ (twoRes P Q *ᵥ f) = (M : ℂ)⁻¹ * (orbDiag u * P * orbDiag f * Q).trace := by
  have e : ∀ i, (orbDiag u * P * orbDiag f * Q : Matrix (σ × Fin M) (σ × Fin M) ℂ) i i =
      ∑ j, u i.1 * P i j * f j.1 * Q j i := by
    intro i
    rw [Matrix.mul_apply]
    simp only [orbDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.trace, Matrix.diag_apply, e]
  simp only [dotProduct, Matrix.mulVec, twoRes, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The squared Hilbert–Schmidt norm of `diag(u) G`. -/
lemma hs_orbDiag_mul_le (u : σ → ℂ) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) {a : ℝ}
    (hG : ∀ x, ‖siteProj M x * G‖ ≤ a) :
    ∑ p, ∑ q, ‖((orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) * G) p q‖ ^ 2 ≤ M * a ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
  have e : ∀ p q, ‖((orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ) * G) p q‖ ^ 2 = ‖u p.1‖ ^ 2 * ‖G p q‖ ^ 2 := by
    intro p q
    simp [orbDiag, Matrix.diagonal_mul, mul_pow]
  simp only [e, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type (fun p : σ × Fin M => ‖u p.1‖ ^ 2 * ∑ q, ‖G p q‖ ^ 2)]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := sum_site_row_sq_le G x
  have h2 : ‖siteProj M x * G‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG x) 2
  have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ‖u x‖ ^ 2 * ∑ a : Fin M, ∑ q, ‖G (x, a) q‖ ^ 2 ≤ ‖u x‖ ^ 2 * (M * a ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) (sq_nonneg _)
    _ = M * a ^ 2 * ‖u x‖ ^ 2 := by ring

/-- The squared Hilbert–Schmidt norm of `G diag(u)`. -/
lemma hs_mul_orbDiag_le (u : σ → ℂ) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) {a : ℝ}
    (hG : ∀ x, ‖G * siteProj M x‖ ≤ a) :
    ∑ p, ∑ q, ‖(G * (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ)) p q‖ ^ 2 ≤ M * a ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
  have e : ∀ p q, ‖(G * (orbDiag u : Matrix (σ × Fin M) (σ × Fin M) ℂ)) p q‖ ^ 2 = ‖u q.1‖ ^ 2 * ‖G p q‖ ^ 2 := by
    intro p q
    simp [orbDiag, Matrix.mul_diagonal, mul_pow, mul_comm]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Fintype.sum_prod_type (fun q : σ × Fin M => ‖u q.1‖ ^ 2 * ∑ p, ‖G p q‖ ^ 2)]
  simp only [← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := sum_site_col_sq_le G x
  have h2 : ‖G * siteProj M x‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG x) 2
  have h3 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ‖u x‖ ^ 2 * ∑ a : Fin M, ∑ q, ‖G q (x, a)‖ ^ 2 ≤ ‖u x‖ ^ 2 * (M * a ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) (sq_nonneg _)
    _ = M * a ^ 2 * ‖u x‖ ^ 2 := by ring

end Orbital

end QD.Lib.ResidualBox
