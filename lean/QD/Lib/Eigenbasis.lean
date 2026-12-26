module

public import QD.Defs.M1.Transforms
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: relative norms in a basis where the form is diagonal

Real diagonal matrices `dg`, operator norm against the pairing `f^* Y w`, and the factorization criterion: for `e ≥ 0`,
`relNorm (dg e) Y ≤ C` exactly when `Y = √e Z √e` with `‖Z‖ ≤ C`. Used after passing to an eigenbasis of `1 - S`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Euclidean norm of a vector. -/
noncomputable def nv (f : n → ℂ) : ℝ := ‖WithLp.toLp 2 f‖

/-- The diagonal matrix of a real function. -/
noncomputable def dg (d : n → ℝ) : Matrix n n ℂ := Matrix.diagonal fun k => (d k : ℂ)

/-- The product of two real diagonal matrices. -/
lemma dg_mul (a b : n → ℝ) : dg a * dg b = dg fun k => a k * b k := by
  simp [dg, Matrix.diagonal_mul_diagonal]

omit [Fintype n] in
/-- The diagonal matrix of the constant `1` is the identity. -/
lemma dg_one : dg (fun _ : n => (1 : ℝ)) = 1 := by
  simp [dg]

omit [Fintype n] in
/-- A real diagonal matrix is Hermitian. -/
lemma dg_star (a : n → ℝ) : star (dg a) = dg a := by
  rw [Matrix.star_eq_conjTranspose, dg, Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  simp

/-- The operator norm of a real diagonal matrix is at most a bound on its entries. -/
lemma norm_dg_le {d : n → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, |d k| ≤ C) : ‖dg d‖ ≤ C := by
  rw [dg, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC).2 fun k => ?_
  simpa using h k

/-- The operator norm of a diagonal matrix is at most a bound on its entries. -/
lemma norm_diagonal_le {d : n → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖d k‖ ≤ C) : ‖Matrix.diagonal d‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).2 h

/-- Submultiplicativity with given bounds for the two factors. -/
lemma norm_mul_le_of {A B : Matrix n n ℂ} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

/-- `|f^* Y w| ≤ ‖Y‖ ‖f‖ ‖w‖`. -/
lemma dot_le (Y : Matrix n n ℂ) (f w : n → ℂ) : ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ ‖Y‖ * nv f * nv w := by
  have h : star f ⬝ᵥ (Y *ᵥ w) = inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 (Y *ᵥ w)) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 := Matrix.l2_opNorm_mulVec Y (WithLp.toLp 2 w)
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (le_of_eq ?_)
  unfold nv
  ring

/-- The operator norm is at most `C` if `|f^* Y w| ≤ C ‖f‖ ‖w‖` for all `f, w`. -/
lemma norm_le_of_dot {Y : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ C * nv f * nv w) : ‖Y‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  set v := Matrix.toEuclideanCLM (𝕜 := ℂ) Y x with hv
  have h1 := h v.ofLp x.ofLp
  have h2 : star v.ofLp ⬝ᵥ (Y *ᵥ x.ofLp) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
  have h3 : ‖v‖ * ‖v‖ ≤ C * ‖v‖ * ‖x‖ := h1
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left (h3.trans_eq (by ring)) h0

/-- A diagonal matrix with entries of modulus at most `1` does not increase the Euclidean norm. -/
lemma nv_dg_le {d : n → ℝ} (h : ∀ k, |d k| ≤ 1) (f : n → ℂ) : nv (dg d *ᵥ f) ≤ nv f := by
  have h1 := Matrix.l2_opNorm_mulVec (dg d) (WithLp.toLp 2 f)
  refine le_trans h1 ?_
  exact (mul_le_mul_of_nonneg_right (norm_dg_le zero_le_one h) (norm_nonneg _)).trans_eq (one_mul _)

/-- Moving the two diagonal factors of `D Y D` onto the vectors. -/
lemma dot_dg_sandwich (r : n → ℝ) (Y : Matrix n n ℂ) (f w : n → ℂ) :
    star f ⬝ᵥ ((dg r * Y * dg r) *ᵥ w) = star (dg r *ᵥ f) ⬝ᵥ (Y *ᵥ (dg r *ᵥ w)) := by
  have h : star (dg r *ᵥ f) = star f ᵥ* dg r := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, dg_star]
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- The square root of the form of `diag e`, `e ≥ 0`, is the norm of `√e f`. -/
lemma sqrt_form {e : n → ℝ} (he : ∀ k, 0 ≤ e k) (f : n → ℂ) :
    √((star f ⬝ᵥ (dg e *ᵥ f)).re) = nv (dg (fun k => √(e k)) *ᵥ f) := by
  rw [nv, EuclideanSpace.norm_eq]
  congr 1
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dg, Matrix.mulVec_diagonal, Pi.star_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (he k)]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A factorization `Y = √e Z √e` bounds the relative norm by `‖Z‖`. -/
lemma relNorm_le_of_fac {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {Y Z : Matrix n n ℂ} {C : ℝ} (hZ : ‖Z‖ ≤ C)
    (hY : Y = dg (fun k => √(e k)) * Z * dg (fun k => √(e k))) : relNorm (dg e) Y ≤ ENNReal.ofReal C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hZ
  refine sInf_le fun f w => ?_
  rw [sqrt_form he, sqrt_form he, ← ofReal_norm, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (show 0 ≤ C * nv (dg (fun k => √(e k)) *ᵥ f) from mul_nonneg hC (norm_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hY, dot_dg_sandwich]
  refine (dot_le _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (norm_nonneg _)) (norm_nonneg _)

/-- Conversely a relative norm at most `C` gives such a factorization. -/
lemma fac_of_relNorm {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {Y : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : relNorm (dg e) Y ≤ ENNReal.ofReal C) :
    ∃ Z : Matrix n n ℂ, ‖Z‖ ≤ C ∧ Y = dg (fun k => √(e k)) * Z * dg (fun k => √(e k)) := by
  set r : n → ℝ := fun k => √(e k) with hr
  have key : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ C * nv (dg r *ᵥ f) * nv (dg r *ᵥ w) := by
    intro f w
    set α := nv (dg r *ᵥ f) with hα
    set β := nv (dg r *ᵥ w) with hβ
    have hα0 : 0 ≤ α := norm_nonneg _
    have hβ0 : 0 ≤ β := norm_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < α * β + 1 := by positivity
    set δ := ε / (α * β + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε hd
    have hlt : relNorm (dg e) Y < ENNReal.ofReal (C + δ) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨K, hK, hKlt⟩ := sInf_lt_iff.1 hlt
    have h1 := (hK f w).trans (mul_le_mul_left (mul_le_mul_left hKlt.le _) _)
    rw [sqrt_form he, sqrt_form he, ← hr, ← hα, ← hβ, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hα0),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by linarith) hα0) hβ0)] at h1
    have h2 : δ * (α * β) ≤ ε := by
      have h3 : δ * (α * β + 1) = ε := div_mul_cancel₀ _ hd.ne'
      nlinarith
    nlinarith
  set ri : n → ℝ := fun k => (r k)⁻¹ with hri
  have hri1 : ∀ k, |r k * ri k| ≤ 1 := by
    intro k
    rcases eq_or_ne (r k) 0 with h0 | h0
    · simp [hri, h0]
    · simp [hri, mul_inv_cancel₀ h0]
  refine ⟨dg ri * Y * dg ri, norm_le_of_dot hC fun f w => ?_, ?_⟩
  · rw [dot_dg_sandwich]
    refine (key _ _).trans ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dg_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (nv_dg_le hri1 f) hC) (nv_dg_le hri1 w) (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg _))
  · have h0 : ∀ j k, r j = 0 ∨ r k = 0 → Y j k = 0 := by
      intro j k hjk
      have h1 := key (Pi.single j 1) (Pi.single k 1)
      have hz : ∀ i, r i = 0 → nv (dg r *ᵥ Pi.single i 1) = 0 := by
        intro i hi
        have : dg r *ᵥ Pi.single i 1 = 0 := by
          funext l
          rcases eq_or_ne l i with rfl | hl
          · simp [dg, Matrix.mulVec_diagonal, hi]
          · simp [dg, Matrix.mulVec_diagonal, hl]
        rw [this, nv, WithLp.toLp_zero, norm_zero]
      have h2 : star (Pi.single j 1 : n → ℂ) ⬝ᵥ (Y *ᵥ Pi.single k 1) = Y j k := by
        simp
      rw [h2] at h1
      rcases hjk with hj | hk
      · rw [hz j hj, mul_zero, zero_mul] at h1
        exact norm_le_zero_iff.1 h1
      · rw [hz k hk, mul_zero] at h1
        exact norm_le_zero_iff.1 h1
    ext j k
    have hent : (dg r * (dg ri * Y * dg ri) * dg r) j k = (r j : ℂ) * ((ri j : ℂ) * Y j k * (ri k : ℂ)) * (r k : ℂ) := by
      simp only [dg, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hent]
    by_cases hj : r j = 0
    · rw [h0 j k (Or.inl hj)]
      simp
    by_cases hk : r k = 0
    · rw [h0 j k (Or.inr hk)]
      simp
    have hj' : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hj
    have hk' : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    simp only [hri, Complex.ofReal_inv]
    field_simp

end QD.Lib
