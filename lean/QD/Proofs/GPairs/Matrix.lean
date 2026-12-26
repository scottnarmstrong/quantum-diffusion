module

public import QD.Defs.M1.Matrices
public import QD.Defs.M5.Linear
public import QD.Lib.BlockDecay
public import QD.Lib.BlockSchur
public import QD.Lib.MatrixNorms
public import QD.Lib.MatrixBasics
public import QD.Lib.SchurComplement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 9.13: matrix bounds and the resolvent identity
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.GPairs

/-- The inclusion matrix of an injective family of coordinates is a contraction. -/
lemma norm_inclusion_le {ν μ : Type*} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] {h : μ → ν}
    (hh : Function.Injective h) : ‖(1 : Matrix ν ν ℂ).submatrix id h‖ ≤ 1 := by
  have h1 : ((1 : Matrix ν ν ℂ).submatrix id h)ᴴ * (1 : Matrix ν ν ℂ).submatrix id h = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul (1 : Matrix ν ν ℂ) 1 h id h Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ hh]
  have h2 : ‖(1 : Matrix μ μ ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty μ with he | he
    · rw [Subsingleton.elim (1 : Matrix μ μ ℂ) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  have h3 := Matrix.l2_opNorm_conjTranspose_mul_self ((1 : Matrix ν ν ℂ).submatrix id h)
  rw [h1] at h3
  nlinarith [norm_nonneg ((1 : Matrix ν ν ℂ).submatrix id h)]

/-- The operator norm of a submatrix along injections. -/
lemma norm_submatrix_le_of_injective {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (A : Matrix ι κ ℂ) {f : α → ι} {g : β → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have e : A.submatrix f g = ((1 : Matrix ι ι ℂ).submatrix id f)ᴴ * A * (1 : Matrix κ κ ℂ).submatrix id g := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h1 : ‖((1 : Matrix ι ι ℂ).submatrix id f)ᴴ * A‖ ≤ ‖A‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [Matrix.l2_opNorm_conjTranspose]
    exact norm_inclusion_le hf
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_inclusion_le hg)).trans h1

/-- A submatrix whose rows lie over the sites `S` and whose columns lie over `T`, when all these blocks are at most
`δ`. -/
lemma norm_submatrix_le_of_blocks {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (S T : Finset Λ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x ∈ S, ∀ y ∈ T, ‖block G x y‖ ≤ δ) {α β : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] {f : α → Λ × Fin M} {g : β → Λ × Fin M} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfS : ∀ a, (f a).1 ∈ S) (hgT : ∀ b, (g b).1 ∈ T) :
    ‖G.submatrix f g‖ ≤ δ * (S.card + T.card) := by
  set B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.of fun p q => if p.1 ∈ S ∧ q.1 ∈ T then G p q else 0 with hB
  have e : G.submatrix f g = B.submatrix f g := by
    ext a b
    simp [hB, hfS a, hgT b]
  rw [e]
  refine (norm_submatrix_le_of_injective B hf hg).trans ?_
  set K : Λ → Λ → ℝ := fun x y => δ * ((if x ∈ S ∧ y ∈ T then 1 else 0) + (if y ∈ S ∧ x ∈ T then 1 else 0)) with hK
  have hK0 : ∀ x y, 0 ≤ K x y := fun x y => by
    refine mul_nonneg hδ (add_nonneg ?_ ?_) <;> split_ifs <;> norm_num
  refine QD.Lib.BlockSchur.norm_le_of_block_le B K _ (by positivity) hK0 (fun x y => ?_) (fun x => ?_) fun x y => ?_
  · simp only [hK, add_comm]
  · simp only [hK, ← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    rw [add_comm (S.card : ℝ)]
    have hcount : ∀ (U : Finset Λ) (p : Λ → Prop) [DecidablePred p], (∀ y, p y → y ∈ U) →
        (∑ y, if p y then (1 : ℝ) else 0) ≤ U.card := by
      intro U p _ hp
      rw [Finset.sum_boole]
      exact Nat.cast_le.2 (Finset.card_le_card fun y hy => hp y (Finset.mem_filter.1 hy).2)
    exact add_le_add (hcount T _ fun y hy => hy.2) (hcount S _ fun y hy => hy.1)
  · by_cases hxy : x ∈ S ∧ y ∈ T
    · have eb : block B x y = block G x y := by
        ext a b
        simp [block, hB, hxy]
      rw [eb]
      refine (h x hxy.1 y hxy.2).trans ?_
      simp only [hK, ite_eq_left hxy]
      refine le_mul_of_one_le_right hδ (le_add_of_nonneg_right ?_)
      split_ifs <;> norm_num
    · have eb : block B x y = 0 := by
        ext a b
        simp only [block, hB, Matrix.of_apply, ite_eq_right hxy, Matrix.zero_apply]
      rw [eb, norm_zero]
      exact hK0 x y

/-- The resolvent identity on the compression (proof of Lemma 9.13): if no entry of `H` joins `P` to
the
complement of `P ∪ O`, then
`G_P = (G)_{PP} + (G)_{PO} H_{OP} G_P`. -/
lemma matResolvent_compress_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (P O : Finset ι) (hOP : ∀ v ∈ O, v ∉ P) (h0 : ∀ v, v ∉ P → v ∉ O → ∀ u ∈ P, H v u = 0) :
    matResolvent (compress H P) z = compress (matResolvent H z) P +
      rectBlock (matResolvent H z) P O * rectBlock H O P * matResolvent (compress H P) z := by
  set G := matResolvent H z with hG
  set A := H - z • (1 : Matrix ι ι ℂ) with hA
  set R := matResolvent (compress H P) z with hR
  have hGA : G * A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hz))
  have hAR : (compress H P - z • (1 : Matrix P P ℂ)) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      (QD.Lib.SchurComplement.isUnit_sub_smul (hH.submatrix _) hz))
  have hPP : rectBlock A P P = compress H P - z • (1 : Matrix P P ℂ) := QD.Lib.SchurComplement.compress_sub_smul H P z
  have hPc : rectBlock A Pᶜ P = rectBlock H Pᶜ P :=
    QD.Lib.SchurComplement.rectBlock_sub_smul_off (fun i hi => Finset.mem_compl.1 hi) H z
  have hOc : rectBlock G P Pᶜ * rectBlock H Pᶜ P = rectBlock G P O * rectBlock H O P := by
    ext p q
    simp only [Matrix.mul_apply, rectBlock, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort Pᶜ fun v => G p v * H v q, Finset.sum_coe_sort O fun v => G p v * H v q]
    refine (Finset.sum_subset (fun v hv => Finset.mem_compl.2 (hOP v hv)) fun v hv hv' => ?_).symm
    rw [h0 v (Finset.mem_compl.1 hv) hv' q q.2, mul_zero]
  have h1 : rectBlock G P P * (compress H P - z • (1 : Matrix P P ℂ)) + rectBlock G P O * rectBlock H O P = 1 := by
    rw [← hPP, ← hOc, ← hPc, ← QD.Lib.SchurComplement.rectBlock_mul_split, hGA]
    exact Matrix.submatrix_one _ Subtype.val_injective
  have h2 := congrArg (· * R) h1
  simp only [Matrix.add_mul, Matrix.mul_assoc, hAR, Matrix.mul_one, Matrix.one_mul] at h2
  rw [Matrix.mul_assoc]
  exact h2.symm

/-- `‖(H - z)⁻¹‖ ≤ 1 / Im z` for Hermitian `H`. -/
lemma norm_matResolvent_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) : ‖matResolvent H z‖ ≤ (z.im)⁻¹ := by
  refine QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ (QD.Lib.SchurComplement.isUnit_sub_smul hH hz) hz fun v => ?_
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_im, h0, QD.Lib.MatrixBasics.star_dotProduct_self, Complex.im_mul_ofReal]
  linarith

/-- `‖B‖_HS² ≤ (number of columns) ‖B‖²`. -/
lemma hsNorm_sq_le_card_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    hsNorm B ^ 2 ≤ Fintype.card n * ‖B‖ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (‖B‖ ^ 2) fun j _ => ?_).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le B (Pi.single j 1)
  have e : ∑ k, ‖(Pi.single j 1 : n → ℂ) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  simpa [e, Matrix.mulVec_single_one] using h

/-- The triangle inequality for the Hilbert–Schmidt norm, in the form used to subtract an error. -/
lemma hsNorm_add_ge {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsNorm A - hsNorm B ≤ hsNorm (A + B) := by
  have h : ∀ C : Matrix m n ℂ, hsNorm C = ‖(WithLp.toLp 2 fun p : m × n => C p.1 p.2 : EuclideanSpace ℂ (m × n))‖ :=
    fun C => by rw [hsNorm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rw [h, h, h]
  exact norm_sub_le_norm_add (WithLp.toLp 2 fun p : m × n => A p.1 p.2 : EuclideanSpace ℂ (m × n))
    (WithLp.toLp 2 fun p : m × n => B p.1 p.2)

/-- The sum of the entries over `S × T` is at most `‖A‖ √(|S| |T|)`: the matrix applied to the indicators. -/
lemma norm_sum_entries_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (S T : Finset n) :
    ‖∑ x ∈ S, ∑ y ∈ T, A x y‖ ≤ ‖A‖ * (√S.card * √T.card) := by
  set v : n → ℂ := fun y => if y ∈ T then 1 else 0 with hv
  have hAv : ∀ x, (A *ᵥ v) x = ∑ y ∈ T, A x y := fun x => by
    simp [hv, Matrix.mulVec, dotProduct, Finset.sum_ite_mem]
  have hv2 : ∑ y, ‖v y‖ ^ 2 = (T.card : ℝ) := by
    simp [hv, apply_ite (‖·‖ : ℂ → ℝ), ite_pow, Finset.sum_ite_mem]
  have h1 : ∑ x ∈ S, ‖(A *ᵥ v) x‖ ^ 2 ≤ ‖A‖ ^ 2 * T.card := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _).trans ?_
    rw [← hv2]
    exact QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A v
  have h2 : (∑ x ∈ S, ‖(A *ᵥ v) x‖) ^ 2 ≤ (‖A‖ * (√S.card * √T.card)) ^ 2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  simp only [← hAv]
  exact (norm_sum_le _ _).trans (le_of_sq_le_sq h2 (by positivity))

end QD.GPairs
