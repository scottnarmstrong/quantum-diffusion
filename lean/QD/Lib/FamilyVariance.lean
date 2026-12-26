module

public import QD.Defs.M2.Displacement
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the variance of a family of matrices and its concatenations (§6)

`√𝒱(B)` is the larger of the norms of the row and column concatenations (§6.4). The bounds for
products follow by writing the row of `Z B Z'` and the sum `∑ B Z B'` as products with the block diagonal of copies of a matrix.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.FamilyVariance

variable {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The row concatenation of a family. -/
@[expose] def row (B : ι → Matrix m n ℂ) : Matrix m (ι × n) ℂ :=
  Matrix.of fun p iq => B iq.1 p iq.2

/-- The column concatenation of a family. -/
@[expose] def col (B : ι → Matrix m n ℂ) : Matrix (ι × m) n ℂ :=
  Matrix.of fun ip q => B ip.1 ip.2 q

/-- The block diagonal of copies of `Z`, one for each index. -/
@[expose] def copies (ι : Type*) [DecidableEq ι] {a b : Type*} (Z : Matrix a b ℂ) : Matrix (ι × a) (ι × b) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then Z x.2 y.2 else 0

/-- A bound for the operator norm from a bound for the squared norms of the images. -/
lemma norm_le_of_sum_sq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : b → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ j, ‖v j‖ ^ 2) : ‖A‖ ≤ C := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

omit [DecidableEq m] in
lemma norm_copies_le (Z : Matrix m n ℂ) : ‖copies ι Z‖ ≤ ‖Z‖ := by
  refine norm_le_of_sum_sq _ _ (norm_nonneg _) fun v => ?_
  have e : ∀ (i : ι) (p : m), (copies ι Z *ᵥ v) (i, p) = (Z *ᵥ fun q => v (i, q)) p := by
    intro i p
    simp only [Matrix.mulVec, dotProduct, copies, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [e]
  exact QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le Z _

omit [DecidableEq ι] [Fintype m] [DecidableEq m] [DecidableEq n] in
lemma row_mul_conjTranspose (B : ι → Matrix m n ℂ) : row B * (row B)ᴴ = ∑ i, B i * (B i)ᴴ := by
  ext p p'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, row, Matrix.of_apply,
    Fintype.sum_prod_type]

omit [DecidableEq ι] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma conjTranspose_col_mul (B : ι → Matrix m n ℂ) : (col B)ᴴ * col B = ∑ i, (B i)ᴴ * B i := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, col, Matrix.of_apply,
    Fintype.sum_prod_type]

/-- The square root of the variance is the larger of the norms of the two concatenations. -/
lemma sqrt_familyVariance (B : ι → Matrix m n ℂ) : √(familyVariance B) = max ‖row B‖ ‖col B‖ := by
  have h1 : matOpNorm (∑ i, B i * (B i)ᴴ) = ‖row B‖ ^ 2 := by
    change ‖∑ i, B i * (B i)ᴴ‖ = _
    rw [← row_mul_conjTranspose]
    have := Matrix.l2_opNorm_conjTranspose_mul_self (row B)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at this
    rw [this, sq]
  have h2 : matOpNorm (∑ i, (B i)ᴴ * B i) = ‖col B‖ ^ 2 := by
    change ‖∑ i, (B i)ᴴ * B i‖ = _
    rw [← conjTranspose_col_mul, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have e : familyVariance B = max ‖row B‖ ‖col B‖ ^ 2 := by
    rw [familyVariance, h1, h2]
    rcases le_total ‖row B‖ ‖col B‖ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  rw [e, Real.sqrt_sq (le_max_of_le_left (norm_nonneg _))]

omit [DecidableEq ι] in
lemma familyVariance_nonneg (B : ι → Matrix m n ℂ) : 0 ≤ familyVariance B :=
  le_max_of_le_left (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ i, B i * (B i)ᴴ)))

omit [DecidableEq m] in
/-- Entrywise conjugation does not increase the operator norm. -/
lemma norm_map_conj_le (A : Matrix m n ℂ) : ‖A.map conj‖ ≤ ‖A‖ := by
  refine norm_le_of_sum_sq _ _ (norm_nonneg _) fun v => ?_
  have e : ∀ i, ‖(A.map conj *ᵥ v) i‖ = ‖(A *ᵥ star v) i‖ := by
    intro i
    have h : (A.map conj *ᵥ v) i = star ((A *ᵥ star v) i) := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.map_apply, Pi.star_apply,
        Complex.star_def, Complex.conj_conj]
    rw [h, norm_star]
  simp only [e]
  refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A (star v)).trans_eq ?_
  simp only [Pi.star_apply, norm_star]

/-- The transpose of a Hermitian matrix has the same norm. -/
lemma norm_transpose_of_isHermitian (A : Matrix m m ℂ) (h : A.IsHermitian) : ‖Aᵀ‖ = ‖A‖ := by
  have e : Aᵀ = A.map conj := by
    ext i j
    exact (h.apply j i).symm
  have e' : (A.map conj).map conj = A := by
    ext i j
    simp
  rw [e]
  refine le_antisymm (norm_map_conj_le A) ?_
  have := norm_map_conj_le (A.map conj)
  rwa [e'] at this

omit [DecidableEq ι] in
lemma familyVariance_transpose (B : ι → Matrix m n ℂ) : familyVariance (fun i => (B i)ᵀ) = familyVariance B := by
  have h1 : ∑ i, (B i)ᵀ * ((B i)ᵀ)ᴴ = (∑ i, (B i)ᴴ * B i)ᵀ := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_mul]
    rfl
  have h2 : ∑ i, ((B i)ᵀ)ᴴ * (B i)ᵀ = (∑ i, B i * (B i)ᴴ)ᵀ := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_mul]
    rfl
  have s1 : (∑ i, (B i)ᴴ * B i).IsHermitian := by
    rw [← conjTranspose_col_mul]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have s2 : (∑ i, B i * (B i)ᴴ).IsHermitian := by
    rw [← row_mul_conjTranspose]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  unfold familyVariance
  rw [h1, h2, max_comm]
  exact congrArg₂ max (norm_transpose_of_isHermitian _ s2) (norm_transpose_of_isHermitian _ s1)

/-- `𝒱(Z B Z')^{1/2} ≤ ‖Z‖ 𝒱(B)^{1/2} ‖Z'‖`. -/
lemma sqrt_familyVariance_mul_le {m' n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (B : ι → Matrix m n ℂ) (Z : Matrix m' m ℂ) (Z' : Matrix n n' ℂ) :
    √(familyVariance fun i => Z * B i * Z') ≤ ‖Z‖ * √(familyVariance B) * ‖Z'‖ := by
  rw [sqrt_familyVariance, sqrt_familyVariance]
  have hr : row (fun i => Z * B i * Z') = Z * row B * copies ι Z' := by
    ext p ⟨i, q⟩
    have e : (Z * row B * copies ι Z') p (i, q) = (Z * B i * Z') p q := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [copies, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [Matrix.mul_apply, row, Matrix.of_apply]
    exact e.symm
  have hc : col (fun i => Z * B i * Z') = copies ι Z * col B * Z' := by
    ext ⟨i, p⟩ q
    have e : (copies ι Z * col B * Z') (i, p) q = (Z * B i * Z') p q := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine congrArg (· * Z' r q) ?_
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [copies, col, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact e.symm
  refine max_le ?_ ?_
  · rw [hr]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (norm_copies_le _) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))))
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  · rw [hc]
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (norm_copies_le _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))

/-- `‖∑ B_ι Z B'_ι‖ ≤ 𝒱(B)^{1/2} ‖Z‖ 𝒱(B')^{1/2}`: the row, the copies of `Z` and the column. -/
lemma norm_sum_mul_le {n' p : Type*} [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
    (B : ι → Matrix m n ℂ) (Z : Matrix n n' ℂ) (B' : ι → Matrix n' p ℂ) :
    ‖∑ i, B i * Z * B' i‖ ≤ √(familyVariance B) * ‖Z‖ * √(familyVariance B') := by
  have e : ∑ i, B i * Z * B' i = row B * copies ι Z * col B' := by
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg (· * B' i r b) ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [copies, row, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [e, sqrt_familyVariance, sqrt_familyVariance]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (le_max_right _ _) (norm_nonneg _)
    (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _)))
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (le_max_left _ _) (norm_copies_le _) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))

end QD.Lib.FamilyVariance
