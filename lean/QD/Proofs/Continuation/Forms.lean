module

public import QD.Proofs.Continuation.Basic
public import QD.Lib.MatrixBasics
public import QD.Lib.Transforms

/-!
# Seminorms of nonnegative functions of a Hermitian matrix, and sandwiches in the relative norm

`qf E f = √(re f^* E f)`. For `E = U diag(e) U^*` with `θ ≤ e ≤ 1` a matrix `P` with `‖P - 1‖ ≤ K √θ` changes `qf E` by at most
the factor `1 + K` (proof of Proposition 5.9: "multiplication by `ℰ^{1/2}` and `ℰ^{-1/2}` introduces at most
`√((|Δ| + τ')/|Δ|)`"), and a
sandwich `Pᵗ Z Q` has relative norm at most the product of the factors times that of `Z`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The seminorm `√(re f^* E f)` of the form `E`. -/
noncomputable def qf (E : Matrix n n ℂ) (f : n → ℂ) : ℝ :=
  √((star f ⬝ᵥ (E *ᵥ f)).re)

omit [DecidableEq n] in
lemma qf_nonneg (E : Matrix n n ℂ) (f : n → ℂ) : 0 ≤ qf E f :=
  Real.sqrt_nonneg _

omit [DecidableEq n] in
lemma qf_zero (E : Matrix n n ℂ) : qf E 0 = 0 := by
  simp [qf]

lemma norm_transpose (A : Matrix n n ℂ) : ‖Aᵀ‖ = ‖A‖ :=
  le_antisymm (QD.Lib.MatrixBasics.norm_transpose_le_self A)
    (by simpa using QD.Lib.MatrixBasics.norm_transpose_le_self Aᵀ)

lemma norm_transpose_conj (A : Matrix n n ℂ) : ‖Aᵀᴴ‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_conjTranspose, norm_transpose]

lemma nv_mulVec_le (P : Matrix n n ℂ) (w : n → ℂ) : nv (P *ᵥ w) ≤ ‖P‖ * nv w :=
  Matrix.l2_opNorm_mulVec P (WithLp.toLp 2 w)

section Forms

variable {U : Matrix n n ℂ}

/-- The seminorm of `E = U diag(e) U^*` as a Euclidean norm. -/
lemma qf_fc_eq {e : n → ℝ} (he : ∀ k, 0 ≤ e k) (f : n → ℂ) :
    qf (fc U fun k => (e k : ℂ)) f = ‖WithLp.toLp 2 (fun k => (√(e k) : ℂ) * (star U *ᵥ f) k)‖ := by
  rw [qf, re_dot_fc_real, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (he k)]

/-- The triangle inequality for the seminorm. -/
lemma qf_add_le {e : n → ℝ} (he : ∀ k, 0 ≤ e k) (f g : n → ℂ) :
    qf (fc U fun k => (e k : ℂ)) (f + g) ≤ qf (fc U fun k => (e k : ℂ)) f + qf (fc U fun k => (e k : ℂ)) g := by
  rw [qf_fc_eq he, qf_fc_eq he, qf_fc_eq he]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ext k
  simp [Matrix.mulVec_add, mul_add]

/-- `qf E g ≤ √M ‖g‖` for `e ≤ M`. -/
lemma qf_le_nv (hU : U * star U = 1) {e : n → ℝ} {M : ℝ} (he1 : ∀ k, e k ≤ M) (g : n → ℂ) :
    qf (fc U fun k => (e k : ℂ)) g ≤ √M * nv g := by
  rw [qf, re_dot_fc_real, nv, EuclideanSpace.norm_eq, ← Real.sqrt_mul' _ (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [show ∑ k, ‖(WithLp.toLp 2 g).ofLp k‖ ^ 2 = ∑ k, ‖g k‖ ^ 2 from rfl, ← sum_norm_sq_unitary hU,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (he1 k) (sq_nonneg _)

/-- `‖g‖ ≤ θ^{-1/2} qf E g` for `e ≥ θ > 0`. -/
lemma nv_le_qf (hU : U * star U = 1) {e : n → ℝ} {θ : ℝ} (hθ : 0 < θ) (he : ∀ k, θ ≤ e k) (g : n → ℂ) :
    nv g ≤ (√θ)⁻¹ * qf (fc U fun k => (e k : ℂ)) g := by
  rw [qf, re_dot_fc_real, nv, EuclideanSpace.norm_eq, le_inv_mul_iff₀ (Real.sqrt_pos.2 hθ),
    ← Real.sqrt_mul hθ.le]
  refine Real.sqrt_le_sqrt ?_
  rw [show ∑ k, ‖(WithLp.toLp 2 g).ofLp k‖ ^ 2 = ∑ k, ‖g k‖ ^ 2 from rfl, ← sum_norm_sq_unitary hU,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (he k) (sq_nonneg _)

/-- A matrix with `‖P‖ ≤ K √θ` is bounded by `K` against the seminorm, for `θ ≤ e ≤ 1`. -/
lemma qf_mulVec_le (hU : U * star U = 1) {e : n → ℝ} {θ K : ℝ} (hθ : 0 ≤ θ) (he : ∀ k, θ ≤ e k)
    (he1 : ∀ k, e k ≤ 1) (hK : 0 ≤ K) {P : Matrix n n ℂ} (hP : ‖P‖ ≤ K * √θ) (w : n → ℂ) :
    qf (fc U fun k => (e k : ℂ)) (P *ᵥ w) ≤ K * qf (fc U fun k => (e k : ℂ)) w := by
  rcases hθ.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, mul_zero] at hP
    rw [norm_le_zero_iff.1 hP, Matrix.zero_mulVec, qf_zero]
    exact mul_nonneg hK (qf_nonneg _ _)
  calc _ ≤ √1 * nv (P *ᵥ w) := qf_le_nv hU he1 _
    _ ≤ ‖P‖ * nv w := by rw [Real.sqrt_one, one_mul]; exact nv_mulVec_le P w
    _ ≤ (K * √θ) * ((√θ)⁻¹ * qf (fc U fun k => (e k : ℂ)) w) :=
        mul_le_mul hP (nv_le_qf hU h0 he w) (norm_nonneg _) (by positivity)
    _ = K * qf (fc U fun k => (e k : ℂ)) w := by
        have : √θ ≠ 0 := (Real.sqrt_pos.2 h0).ne'
        field_simp

/-- A matrix with `‖P - 1‖ ≤ K √θ` changes the seminorm by at most `1 + K`. -/
lemma qf_one_add_le (hU : U * star U = 1) {e : n → ℝ} {θ K : ℝ} (hθ : 0 ≤ θ) (he : ∀ k, θ ≤ e k)
    (he1 : ∀ k, e k ≤ 1) (hK : 0 ≤ K) {P : Matrix n n ℂ} (hP : ‖P - 1‖ ≤ K * √θ) (w : n → ℂ) :
    qf (fc U fun k => (e k : ℂ)) (P *ᵥ w) ≤ (1 + K) * qf (fc U fun k => (e k : ℂ)) w := by
  have he0 : ∀ k, 0 ≤ e k := fun k => hθ.trans (he k)
  have hPw : P *ᵥ w = w + (P - 1) *ᵥ w := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [hPw]
  refine (qf_add_le he0 _ _).trans ?_
  have := qf_mulVec_le hU hθ he he1 hK hP w
  linarith

end Forms

omit [DecidableEq n] in
/-- The pairing of a sandwiched matrix. -/
lemma dot_sandwich (P Z Q : Matrix n n ℂ) (f w : n → ℂ) :
    star f ⬝ᵥ ((Pᵀ * Z * Q) *ᵥ w) = star (Pᵀᴴ *ᵥ f) ⬝ᵥ (Z *ᵥ (Q *ᵥ w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    Matrix.dotProduct_mulVec]

omit [DecidableEq n] in
/-- The relative norm of a sandwich `Pᵗ Z Q`. -/
lemma relNorm_sandwich_le {E P Z Q : Matrix n n ℂ} {ρ mP mQ : ℝ} (hρ : 0 ≤ ρ) (hmP : 0 ≤ mP) (hmQ : 0 ≤ mQ)
    (hZ : relNorm E Z ≤ ENNReal.ofReal ρ) (hP : ∀ f, qf E (Pᵀᴴ *ᵥ f) ≤ mP * qf E f)
    (hQ : ∀ w, qf E (Q *ᵥ w) ≤ mQ * qf E w) :
    relNorm E (Pᵀ * Z * Q) ≤ ENNReal.ofReal (mP * mQ * ρ) := by
  refine relNorm_le_of_dot (by positivity) fun f w => ?_
  rw [dot_sandwich]
  refine (dot_le_of_relNorm hρ hZ _ _).trans ?_
  calc ρ * qf E (Pᵀᴴ *ᵥ f) * qf E (Q *ᵥ w) ≤ ρ * (mP * qf E f) * (mQ * qf E w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hP f) hρ) (hQ w) (qf_nonneg _ _)
          (mul_nonneg hρ (mul_nonneg hmP (qf_nonneg _ _)))
    _ = _ := by rw [qf, qf]; ring

omit [DecidableEq n] in
lemma relNorm_sub_comm (Φ A B : Matrix n n ℂ) : relNorm Φ (A - B) = relNorm Φ (B - A) := by
  rw [← QD.Lib.MatrixBasics.relNorm_neg, neg_sub]

end QD.Continuation
