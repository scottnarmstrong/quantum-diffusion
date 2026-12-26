module

public import QD.Statements.M8.M8MaxminorClaim
public import QD.Lib.Eigenbasis
public import QD.Lib.DetBounds
public import QD.Lib.NvNorm
public import Mathlib.Analysis.Matrix.Spectrum
public import QD.Lib.CornerShared

/-!
# Lemma 13.11: the linear algebra

The dissipative bound for a shifted resolvent, Jacobi's identity for complementary minors,
the selection of rows and columns through maximal minors (`M8MaxminorClaim`), and the determinant of a matrix bounded below.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.Lib (nv)

namespace QD.M8Minors

open QD.Lib (sum_extend_mul)

variable {m n ρ : Type*} [Fintype m] [Fintype n] [Fintype ρ]

/-! ### The Euclidean norm of a vector -/

lemma nv_nonneg (f : n → ℂ) : 0 ≤ nv f := norm_nonneg _

lemma nv_sq (f : n → ℂ) : nv f ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [nv, EuclideanSpace.norm_sq_eq]

lemma nv_eq_zero {f : n → ℂ} (h : nv f = 0) : f = 0 := by
  have h1 : WithLp.toLp 2 f = 0 := norm_eq_zero.1 h
  simpa using congrArg WithLp.ofLp h1

lemma nv_sub_le (f g : n → ℂ) : nv f - nv g ≤ nv (f - g) :=
  norm_sub_norm_le (WithLp.toLp 2 f) (WithLp.toLp 2 g)

lemma dotProduct_star_self (f : n → ℂ) : star f ⬝ᵥ f = ((nv f ^ 2 : ℝ) : ℂ) := by
  rw [nv_sq]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

lemma nv_mulVec_le [DecidableEq n] (A : Matrix m n ℂ) (x : n → ℂ) : nv (A *ᵥ x) ≤ ‖A‖ * nv x :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)

/-- `‖Aᴴ a‖² = re (a^* (A Aᴴ) a)`, as complex numbers. -/
lemma nv_conjTranspose_sq (A : Matrix m n ℂ) (a : m → ℂ) :
    ((nv (Aᴴ *ᵥ a) ^ 2 : ℝ) : ℂ) = star a ⬝ᵥ ((A * Aᴴ) *ᵥ a) := by
  rw [← dotProduct_star_self, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

lemma nv_sq_mulVec_isometry [DecidableEq n] {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (x : n → ℂ) : nv (V *ᵥ x) = nv x := by
  have h : ((nv (V *ᵥ x) ^ 2 : ℝ) : ℂ) = ((nv x ^ 2 : ℝ) : ℂ) := by
    rw [← dotProduct_star_self, ← dotProduct_star_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  exact (pow_left_inj₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h)

/-! ### Restriction and extension by zero -/

lemma nv_comp_le {f : m → n} (hf : Function.Injective f) (x : n → ℂ) : nv (x ∘ f) ≤ nv x := by
  refine (pow_le_pow_iff_left₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 ?_
  rw [nv_sq, nv_sq]
  calc ∑ i, ‖(x ∘ f) i‖ ^ 2 = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, ‖x j‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _

lemma nv_extend {f : m → n} (hf : Function.Injective f) (x : m → ℂ) : nv (Function.extend f x 0) = nv x := by
  refine (pow_left_inj₀ (nv_nonneg _) (nv_nonneg _) two_ne_zero).1 ?_
  rw [nv_sq, nv_sq]
  refine (Fintype.sum_of_injective f hf _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    simp
  · rw [hf.extend_apply]

omit [Fintype n] in
/-- The adjoint of a submatrix, applied to a vector. -/
lemma conjTranspose_submatrix_mulVec {m' n' : Type*} [Fintype m'] (A : Matrix m n ℂ) {f : m' → m}
    (hf : Function.Injective f) (g : n' → n) (a : m' → ℂ) :
    (A.submatrix f g)ᴴ *ᵥ a = (Aᴴ *ᵥ Function.extend f a 0) ∘ g := by
  funext j
  change ∑ i, star (A (f i) (g j)) * a i = ∑ i, star (A i (g j)) * Function.extend f a 0 i
  simp_rw [mul_comm (star _)]
  exact (sum_extend_mul hf a fun i => star (A i (g j))).symm

/-! ### The dissipative bound (proof of Lemma 13.11) -/

/-- If `u^* (H - E - i diag d) u = u^* f`, `d ≥ 0`, `d ≥ c` on `S` and `f` is supported on `S`, then `c ‖u_S‖ ≤ ‖f‖`. -/
lemma mul_nv_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ)
    (d : ι → ℝ) (u f : ι → ℂ)
    (h : star u ⬝ᵥ ((H - (E : ℂ) • (1 : Matrix ι ι ℂ) - Complex.I • Matrix.diagonal fun i => (d i : ℂ)) *ᵥ u) =
      star u ⬝ᵥ f)
    (hd : ∀ i, 0 ≤ d i) (S : Finset ι) (c : ℝ) (hc : ∀ i ∈ S, c ≤ d i) (hf : ∀ i ∉ S, f i = 0) :
    c * nv (fun i => if i ∈ S then u i else 0) ≤ nv f := by
  set uS : ι → ℂ := fun i => if i ∈ S then u i else 0 with huS
  have h1 : (star u ⬝ᵥ (H *ᵥ u)).im = 0 := hH.im_star_dotProduct_mulVec_self u
  have h2 : (star u ⬝ᵥ u).im = 0 := by rw [dotProduct_star_self, Complex.ofReal_im]
  have h3 : star u ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ u) = ((∑ i, d i * ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, ← Complex.conj_mul']
    ring
  have h4 : (star u ⬝ᵥ f).im = -∑ i, d i * ‖u i‖ ^ 2 := by
    rw [← h, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, h3]
    simp [h1, h2, Complex.mul_im]
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h5 : star u ⬝ᵥ f = star uS ⬝ᵥ f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [huS, hi]
    · rw [hf i hi, mul_zero, mul_zero]
  have h6 : c * nv uS ^ 2 ≤ ∑ i, d i * ‖u i‖ ^ 2 := by
    rw [nv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [huS, ite_eq_left hi]
      exact mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg _)
    · simp only [huS, ite_eq_right hi, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (hd i) (sq_nonneg _)
  have h7 : c * nv uS * nv uS ≤ nv f * nv uS := by
    calc c * nv uS * nv uS = c * nv uS ^ 2 := by ring
      _ ≤ -(star uS ⬝ᵥ f).im := by rw [← h5, h4, neg_neg]; exact h6
      _ ≤ ‖star uS ⬝ᵥ f‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ ≤ nv f * nv uS := (QD.Lib.DetBounds.norm_dot_le_nv _ _).trans_eq (mul_comm _ _)
  rcases (nv_nonneg uS).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact nv_nonneg f
  · exact le_of_mul_le_mul_right h7 h0

/-- `H - E - i diag d` with `H` Hermitian and `d > 0` is invertible. -/
lemma isUnit_dissipative {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (E : ℝ)
    (d : ι → ℝ) {c : ℝ} (hc : 0 < c) (hd : ∀ i, c ≤ d i) :
    IsUnit (H - (E : ℂ) • (1 : Matrix ι ι ℂ) - Complex.I • Matrix.diagonal fun i => (d i : ℂ)) := by
  set A := H - (E : ℂ) • (1 : Matrix ι ι ℂ) - Complex.I • Matrix.diagonal fun i => (d i : ℂ) with hA
  refine Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy => ?_
  have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have h := mul_nv_restrict_le hH E d (x - y) 0 (by rw [← hA, h0]) (fun i => hc.le.trans (hd i)) Finset.univ c
    (fun i _ => hd i) (fun _ _ => rfl)
  simp only [Finset.mem_univ, ite_true] at h
  have h1 : nv (0 : ι → ℂ) = 0 := by rw [nv, WithLp.toLp_zero, norm_zero]
  rw [h1] at h
  have h2 : nv (x - y) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hc) (nv_nonneg _)
  exact sub_eq_zero.1 (nv_eq_zero h2)

/-! ### Jacobi's identity for complementary minors (proof of Lemma 13.11) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

lemma norm_det_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (σ τ : κ ≃ ι) :
    ‖(A.submatrix σ τ).det‖ = ‖A.det‖ := by
  have h : A.submatrix σ τ = (A.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute', Matrix.det_submatrix_equiv_self, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (τ.trans σ.symm)) with h1 | h1 <;> simp [h1]

omit [DecidableEq α] in
/-- An enumeration of the complement of the range of an injective family. -/
lemma exists_compl_emb (e : α → ι) (he : Function.Injective e) :
    ∃ r : Fin (Fintype.card ι - Fintype.card α) ↪ ι, ∀ a j, e a ≠ r j := by
  set s : Finset ι := (Finset.univ.map ⟨e, he⟩)ᶜ with hs
  have hc : s.card = Fintype.card ι - Fintype.card α := by
    rw [hs, Finset.card_compl, Finset.card_map, Finset.card_univ]
  refine ⟨(s.equivFinOfCardEq hc).symm.toEmbedding.trans (Function.Embedding.subtype _), fun a j h => ?_⟩
  have h1 := ((s.equivFinOfCardEq hc).symm j).2
  exact Finset.mem_compl.1 h1 (Finset.mem_map.2 ⟨a, Finset.mem_univ _, h⟩)

omit [DecidableEq ι] [DecidableEq α] in
lemma bijective_sum_elim (e : α → ι) (he : Function.Injective e)
    (r : Fin (Fintype.card ι - Fintype.card α) ↪ ι) (h : ∀ a j, e a ≠ r j) :
    Function.Bijective (Sum.elim e r) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨he.sumElim r.injective h, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel' (Fintype.card_le_of_injective e he)]

/-- Jacobi's identity: a minor of `A` is, in modulus, the complementary minor of `G = A⁻¹` times `det A`. -/
lemma norm_det_compl (A G : Matrix ι ι ℂ) (hAG : A * G = 1) (e e' : α → ι) (he : Function.Injective e)
    (he' : Function.Injective e') (r c : Fin (Fintype.card ι - Fintype.card α) ↪ ι) (hr : ∀ a j, e' a ≠ r j)
    (hc : ∀ a j, e a ≠ c j) :
    ‖(A.submatrix r c).det‖ = ‖(G.submatrix e e').det‖ * ‖A.det‖ := by
  set σ := Equiv.ofBijective _ (bijective_sum_elim e' he' r hr) with hσ
  set τ := Equiv.ofBijective _ (bijective_sum_elim e he c hc) with hτ
  set X : Matrix ι (α ⊕ Fin (Fintype.card ι - Fintype.card α)) ℂ :=
    Matrix.of fun i => Sum.elim (fun a => G i (e' a)) (fun j => (1 : Matrix ι ι ℂ) i (c j)) with hX
  have h1 : (A * X).submatrix σ id = Matrix.fromBlocks 1 (A.submatrix e' c) 0 (A.submatrix r c) := by
    have hl : ∀ i a, (A * X) i (Sum.inl a) = (1 : Matrix ι ι ℂ) i (e' a) := fun i a => by
      rw [← hAG]
      rfl
    have hr' : ∀ i j, (A * X) i (Sum.inr j) = A i (c j) := fun i j => by
      change (A * (1 : Matrix ι ι ℂ)) i (c j) = A i (c j)
      rw [Matrix.mul_one]
    ext (a | i) (b | j)
    · change (A * X) (e' a) (Sum.inl b) = (1 : Matrix α α ℂ) a b
      rw [hl]
      simp only [Matrix.one_apply, he'.eq_iff]
    · exact hr' (e' a) j
    · change (A * X) (r i) (Sum.inl b) = 0
      rw [hl]
      exact Matrix.one_apply_ne (hr b i).symm
    · exact hr' (r i) j
  have h2 : X.submatrix τ id = Matrix.fromBlocks (G.submatrix e e') 0 (G.submatrix c e') 1 := by
    ext (a | i) (b | j)
    · rfl
    · exact Matrix.one_apply_ne (hc a j)
    · rfl
    · change (1 : Matrix ι ι ℂ) (c i) (c j) = (1 : Matrix _ _ ℂ) i j
      simp only [Matrix.one_apply, c.injective.eq_iff]
  have h3 : (A * X).submatrix σ id = A.submatrix σ τ * X.submatrix τ id := by
    rw [Matrix.submatrix_mul_equiv]
  have h4 := congrArg (fun Y => ‖Y.det‖) h3
  simp only [h1, h2, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul, mul_one, norm_mul, norm_det_submatrix_equiv] at h4
  rw [h4, mul_comm]

/-! ### The determinant of a matrix bounded below -/

lemma pow_le_norm_det (D : Matrix α α ℂ) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ a, κ * nv a ≤ nv (Dᴴ *ᵥ a)) :
    κ ^ Fintype.card α ≤ ‖D.det‖ := by
  have hM := Matrix.isHermitian_mul_conjTranspose_self D
  have hev : ∀ i, κ ^ 2 ≤ hM.eigenvalues i := by
    intro i
    set u : α → ℂ := ⇑(hM.eigenvectorBasis i) with hu
    have hn : nv u = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have h1 : nv (Dᴴ *ᵥ u) ^ 2 = hM.eigenvalues i := by
      apply Complex.ofReal_injective
      rw [nv_conjTranspose_sq, hM.mulVec_eigenvectorBasis i, ← hu, dotProduct_smul, dotProduct_star_self, hn]
      simp
    have h2 := h u
    rw [hn, mul_one] at h2
    rw [← h1]
    exact pow_le_pow_left₀ hκ h2 2
  have h1 : ‖D.det‖ ^ 2 = ∏ i, hM.eigenvalues i := by
    apply Complex.ofReal_injective
    have h2 := hM.det_eq_prod_eigenvalues
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj'] at h2
    push_cast
    exact h2
  refine (pow_le_pow_iff_left₀ (pow_nonneg hκ _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h1, ← pow_mul, mul_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg κ) fun i _ => hev i

/-! ### Selection of rows and columns (proof of Lemma 13.11) -/

/-- The selected square part of an isometry, chosen by a maximal minor (`M8MaxminorClaim`). -/
lemma exists_rows (hMM : QD.M8MaxminorClaim.Stmt) [DecidableEq m] {r : ℕ} (V : Matrix m (Fin r) ℂ) (hV : Vᴴ * V = 1) :
    ∃ s : Fin r → m, Function.Injective s ∧
      (∀ b, nv b ≤ √((Fintype.card m : ℝ) * r) * nv (V.submatrix s id *ᵥ b)) ∧
      (∀ b, nv b ≤ √((Fintype.card m : ℝ) * r) * nv ((V.submatrix s id)ᴴ *ᵥ b)) := by
  set φ := Fintype.equivFin m with hφ
  have hV' : (V.submatrix φ.symm id)ᴴ * V.submatrix φ.symm id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_id_id]
  obtain ⟨⟨s, hs, hmax⟩, hrest⟩ := hMM _ r _ hV'
  obtain ⟨hu, -, hnorm⟩ := hrest s hs hmax
  refine ⟨φ.symm ∘ s, φ.symm.injective.comp hs, ?_⟩
  set W := V.submatrix (φ.symm ∘ s) id with hW
  have hWu : IsUnit W := hu
  have hK : ‖W⁻¹‖ ≤ √((Fintype.card m : ℝ) * r) := hnorm
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hWu
  constructor
  · intro b
    have h1 : W⁻¹ *ᵥ (W *ᵥ b) = b := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    calc nv b = nv (W⁻¹ *ᵥ (W *ᵥ b)) := by rw [h1]
      _ ≤ ‖W⁻¹‖ * nv (W *ᵥ b) := nv_mulVec_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (nv_nonneg _)
  · intro b
    have h1 : (W⁻¹)ᴴ *ᵥ (Wᴴ *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hdet,
        Matrix.conjTranspose_one, Matrix.one_mulVec]
    calc nv b = nv ((W⁻¹)ᴴ *ᵥ (Wᴴ *ᵥ b)) := by rw [h1]
      _ ≤ ‖(W⁻¹)ᴴ‖ * nv (Wᴴ *ᵥ b) := nv_mulVec_le _ _
      _ ≤ _ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right hK (nv_nonneg _)

/-- On the span of orthonormal left singular vectors with `μ ≥ t`, the adjoint is bounded below by `√t`. -/
lemma sqrt_mul_nv_le [DecidableEq ρ] (B : Matrix m n ℂ) (U : Matrix m ρ ℂ) (μ : ρ → ℝ) {t : ℝ} (ht : 0 < t)
    (hμ : ∀ j, t ≤ μ j) (hU : Uᴴ * U = 1) (hE : B * Bᴴ * U = U * Matrix.diagonal fun j => (μ j : ℂ)) (w : m → ℂ) :
    √t * nv (Uᴴ *ᵥ w) ≤ nv (Bᴴ *ᵥ w) := by
  set b := Uᴴ *ᵥ w with hb
  set c : ρ → ℂ := fun j => ((μ j : ℂ))⁻¹ * b j with hc
  have hμ0 : ∀ j, (μ j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (ht.trans_le (hμ j)).ne'
  have hdc : Matrix.diagonal (fun j => (μ j : ℂ)) *ᵥ c = b := by
    funext j
    rw [Matrix.mulVec_diagonal, hc]
    exact mul_inv_cancel_left₀ (hμ0 j) _
  have hMU : (B * Bᴴ) *ᵥ (U *ᵥ c) = U *ᵥ b := by
    rw [Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec, hdc]
  have h1 : star (Bᴴ *ᵥ (U *ᵥ c)) ⬝ᵥ (Bᴴ *ᵥ w) = ((nv b ^ 2 : ℝ) : ℂ) := by
    rw [← dotProduct_star_self, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    have h2 : star (U *ᵥ c) ᵥ* (B * Bᴴ) = star (U *ᵥ b) := by
      rw [← hMU, Matrix.star_mulVec (B * Bᴴ), (Matrix.isHermitian_mul_conjTranspose_self B).eq]
    rw [Matrix.dotProduct_mulVec, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← hb]
  have h3 : nv (Bᴴ *ᵥ (U *ᵥ c)) ^ 2 ≤ (nv b / √t) ^ 2 := by
    have h4 : ((nv (Bᴴ *ᵥ (U *ᵥ c)) ^ 2 : ℝ) : ℂ) = ((∑ j, ‖b j‖ ^ 2 / μ j : ℝ) : ℂ) := by
      rw [nv_conjTranspose_sq, hMU, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.star_apply, hc, ← Complex.conj_mul']
      simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    rw [Complex.ofReal_injective h4, div_pow, Real.sq_sqrt ht.le, nv_sq, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (sq_nonneg _) ht (hμ j)
  have h5 : nv (Bᴴ *ᵥ (U *ᵥ c)) ≤ nv b / √t :=
    (pow_le_pow_iff_left₀ (nv_nonneg _) (div_nonneg (nv_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 h3
  have h6 : nv b * nv b ≤ nv b / √t * nv (Bᴴ *ᵥ w) := by
    have h7 := QD.Lib.DetBounds.norm_dot_le_nv (Bᴴ *ᵥ (U *ᵥ c)) (Bᴴ *ᵥ w)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right h5 (nv_nonneg _))
  rcases (nv_nonneg b).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact nv_nonneg _
  · have h8 : nv b ≤ nv (Bᴴ *ᵥ w) / √t := by
      refine le_of_mul_le_mul_left (h6.trans_eq ?_) h0
      ring
    rwa [le_div_iff₀ (Real.sqrt_pos.2 ht), mul_comm] at h8

/-- Many large singular values: a matrix of operator norm at most `K` with a large Hilbert–Schmidt norm has `r` orthonormal
left singular vectors with squared singular values at least `t` (proof of Lemma 13.11). -/
lemma exists_singular_frame [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (r : ℕ) {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hB : ∀ x, nv (Bᴴ *ᵥ x) ≤ K * nv x)
    (hHS : (r : ℝ) * K ^ 2 + (Fintype.card m : ℝ) * t ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2) :
    ∃ (U : Matrix m (Fin r) ℂ) (μ : Fin r → ℝ), (∀ j, t ≤ μ j) ∧ Uᴴ * U = 1 ∧
      B * Bᴴ * U = U * Matrix.diagonal fun j => (μ j : ℂ) := by
  have hM := Matrix.isHermitian_mul_conjTranspose_self B
  set lam := hM.eigenvalues with hlam
  set u : m → m → ℂ := fun i => ⇑(hM.eigenvectorBasis i) with hu
  have hn : ∀ i, nv (u i) = 1 := fun i => hM.eigenvectorBasis.orthonormal.1 i
  have hle : ∀ i, lam i ≤ K ^ 2 := by
    intro i
    have h1 : nv (Bᴴ *ᵥ u i) ^ 2 = lam i := by
      apply Complex.ofReal_injective
      rw [nv_conjTranspose_sq, hu, hM.mulVec_eigenvectorBasis i, dotProduct_smul]
      change (lam i) • (star (u i) ⬝ᵥ u i) = _
      rw [dotProduct_star_self, hn]
      simp
    have h2 := hB (u i)
    rw [hn, mul_one] at h2
    rw [← h1]
    exact pow_le_pow_left₀ (nv_nonneg _) h2 2
  have htr : ∑ i, lam i = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have h1 := hM.trace_eq_sum_eigenvalues
    rw [Matrix.trace] at h1
    refine (h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  set L := Finset.univ.filter fun i => t ≤ lam i with hL
  have hsum : ∑ i, lam i ≤ (L.card : ℝ) * K ^ 2 + (Fintype.card m : ℝ) * t := by
    have h1 : ∀ i, lam i ≤ (if t ≤ lam i then K ^ 2 else 0) + t := by
      intro i
      split_ifs with h
      · linarith [hle i]
      · rw [zero_add]
        exact (not_le.1 h).le
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ]
  have hr : r ≤ L.card := by
    have h1 : (r : ℝ) * K ^ 2 ≤ (L.card : ℝ) * K ^ 2 := by linarith
    exact_mod_cast le_of_mul_le_mul_right h1 (pow_pos hK 2)
  obtain ⟨f, hf⟩ : ∃ f : Fin r ↪ m, ∀ j, f j ∈ L :=
    ⟨(Fin.castLEEmb hr).trans (L.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)),
      fun j => (L.equivFin.symm (Fin.castLE hr j)).2⟩
  refine ⟨Matrix.of fun i j => u (f j) i, fun j => lam (f j), fun j => (Finset.mem_filter.1 (hf j)).2, ?_, ?_⟩
  · ext a b
    have h1 := (orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal) (f a) (f b)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    rw [Matrix.one_apply]
    simp only [f.injective.eq_iff] at h1
    exact h1
  · ext i j
    have h1 := congrFun (hM.mulVec_eigenvectorBasis (f j)) i
    rw [Matrix.mul_diagonal]
    change ((B * Bᴴ) *ᵥ u (f j)) i = u (f j) i * (lam (f j) : ℂ)
    rw [mul_comm]
    exact h1

/-- Rows of a matrix with `‖X a‖ ≥ κ ‖a‖` can be selected so that the square part keeps `κ / √(N r)`: the maximal minor of an
isometry with the same range (proof of Lemma 13.11, "Apply the same argument to the right singular vectors"). -/
lemma exists_rows_of_bounded_below (hMM : QD.M8MaxminorClaim.Stmt) [DecidableEq m] {r : ℕ} (X : Matrix m (Fin r) ℂ)
    {κ : ℝ} (hκ : 0 < κ) (hX : ∀ a, κ * nv a ≤ nv (X *ᵥ a)) :
    ∃ s : Fin r → m, Function.Injective s ∧
      ∀ a, nv (X *ᵥ a) ≤ √((Fintype.card m : ℝ) * r) * nv (X.submatrix s id *ᵥ a) := by
  have hM := Matrix.isHermitian_conjTranspose_mul_self X
  set d := hM.eigenvalues with hd
  set Z : Matrix (Fin r) (Fin r) ℂ := (hM.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) with hZ
  have hZ1 : Zᴴ * Z = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hZ2 : Z * Zᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : Zᴴ * (Xᴴ * X) * Z = Matrix.diagonal fun i => (d i : ℂ) := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hd0 : ∀ i, 0 < d i := by
    intro i
    set u : Fin r → ℂ := ⇑(hM.eigenvectorBasis i) with hu
    have hn : nv u = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have h1 : nv (X *ᵥ u) ^ 2 = d i := by
      apply Complex.ofReal_injective
      rw [← dotProduct_star_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hM.mulVec_eigenvectorBasis i, ← hu, dotProduct_smul, dotProduct_star_self, hn]
      simp [hd]
    have h2 := hX u
    rw [hn, mul_one] at h2
    rw [← h1]
    exact pow_pos (hκ.trans_le h2) 2
  set D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (((√(d i))⁻¹ : ℝ) : ℂ) with hD
  set D' : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => ((√(d i) : ℝ) : ℂ) with hD'
  have hDh : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    exact congrArg _ (funext fun i => Complex.conj_ofReal _)
  have hDD' : D * D' = 1 := by
    rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 (hd0 i)).ne', Complex.ofReal_one]
  have hDdD : D * (Matrix.diagonal fun i => (d i : ℂ)) * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    have h1 : (√(d i))⁻¹ * d i * (√(d i))⁻¹ = 1 := by
      have h2 := Real.mul_self_sqrt (hd0 i).le
      have h3 := (Real.sqrt_pos.2 (hd0 i)).ne'
      field_simp
      rw [sq, h2]
    exact_mod_cast h1
  set V := X * Z * D with hVdef
  have hV : Vᴴ * V = 1 := by
    have h1 : Vᴴ * V = D * (Zᴴ * (Xᴴ * X) * Z) * D := by
      rw [hVdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDh]
      simp only [Matrix.mul_assoc]
    rw [h1, hdiag, hDdD]
  have hXV : X = V * (D' * Zᴴ) := by
    rw [hVdef, Matrix.mul_assoc (X * Z), ← Matrix.mul_assoc D, hDD', Matrix.one_mul, Matrix.mul_assoc, hZ2,
      Matrix.mul_one]
  obtain ⟨s, hs, h1, -⟩ := exists_rows hMM V hV
  refine ⟨s, hs, fun a => ?_⟩
  set b := (D' * Zᴴ) *ᵥ a with hb
  have h2 : X *ᵥ a = V *ᵥ b := by rw [hb, Matrix.mulVec_mulVec, ← hXV]
  have h3 : X.submatrix s id *ᵥ a = V.submatrix s id *ᵥ b := by
    funext i
    exact congrFun h2 (s i)
  rw [h2, nv_sq_mulVec_isometry hV, h3]
  exact h1 b

/-- **Selection of a good square part** (proof of Lemma 13.11): a matrix with operator norm at most `K` and a large
Hilbert–Schmidt
norm has an `r × r` submatrix bounded below by `√t / (√(N r) √(N' r))`. -/
lemma exists_minor (hMM : QD.M8MaxminorClaim.Stmt) [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (r : ℕ) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (hB : ∀ x, nv (Bᴴ *ᵥ x) ≤ K * nv x)
    (hHS : (r : ℝ) * K ^ 2 + (Fintype.card m : ℝ) * t ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2) :
    ∃ (s : Fin r → m) (s' : Fin r → n), Function.Injective s ∧ Function.Injective s' ∧
      ∀ a, √t * nv a ≤
        √((Fintype.card m : ℝ) * r) * √((Fintype.card n : ℝ) * r) * nv ((B.submatrix s s')ᴴ *ᵥ a) := by
  obtain ⟨U, μ, hμ, hU, hE⟩ := exists_singular_frame B r hK ht.le hB hHS
  obtain ⟨s, hs, -, h2⟩ := exists_rows hMM U hU
  set Nr := √((Fintype.card m : ℝ) * r) with hNr
  set X := (B.submatrix s id)ᴴ with hXdef
  have hX1 : ∀ a, √t * nv a ≤ Nr * nv (X *ᵥ a) := by
    intro a
    set w := Function.extend s a 0 with hw
    have h3 : X *ᵥ a = Bᴴ *ᵥ w := by
      rw [hXdef, conjTranspose_submatrix_mulVec B hs]
      rfl
    have h4 : (U.submatrix s id)ᴴ *ᵥ a = Uᴴ *ᵥ w := by
      rw [conjTranspose_submatrix_mulVec U hs]
      rfl
    have h5 := sqrt_mul_nv_le B U μ ht hμ hU hE w
    rw [← h3, ← h4] at h5
    calc √t * nv a ≤ √t * (Nr * nv ((U.submatrix s id)ᴴ *ᵥ a)) :=
          mul_le_mul_of_nonneg_left (h2 a) (Real.sqrt_nonneg _)
      _ = Nr * (√t * nv ((U.submatrix s id)ᴴ *ᵥ a)) := by ring
      _ ≤ Nr * nv (X *ᵥ a) := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    refine ⟨s, fun i => i.elim0, hs, fun i => i.elim0, fun a => ?_⟩
    have h0 : nv a = 0 := by
      have : a = 0 := Subsingleton.elim _ _
      rw [this, nv, WithLp.toLp_zero, norm_zero]
    rw [h0, mul_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (nv_nonneg _)
  have hNr0 : 0 < Nr := by
    have : Nonempty m := ⟨s ⟨0, hr0⟩⟩
    exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hr0))
  have hκ : 0 < √t / Nr := div_pos (Real.sqrt_pos.2 ht) hNr0
  obtain ⟨s', hs', h6⟩ := exists_rows_of_bounded_below hMM X hκ fun a => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNr0, mul_comm (nv _)]
    exact hX1 a
  refine ⟨s, s', hs, hs', fun a => ?_⟩
  have h7 : X.submatrix s' id = (B.submatrix s s')ᴴ := rfl
  rw [← h7, mul_assoc]
  exact (hX1 a).trans (mul_le_mul_of_nonneg_left (h6 a) (Real.sqrt_nonneg _))

end QD.M8Minors
