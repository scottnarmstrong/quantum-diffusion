module

public import QD.Defs.M5.Linear
public import QD.Lib.Eigenbasis
public import QD.Lib.MatrixBasics
public import QD.Lib.DetBounds

/-!
# Determinants, eigenvalues of `Zᴴ Z` and `ς` (for Lemma 9.8)

Bounds on `|det A|` from lower and upper bounds on `‖A v‖`, `ς` of a diagonal matrix, and the comparison
`|det A| ≤ |det(A - i t)|` for Hermitian `A`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Block

open QD.Lib (nv)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in

omit [DecidableEq n] in
lemma nv_sub_le (u v : n → ℂ) : nv (u - v) ≤ nv u + nv v := by
  unfold nv
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

omit [DecidableEq n] in
lemma nv_smul (c : ℂ) (v : n → ℂ) : nv (c • v) = ‖c‖ * nv v := by
  unfold nv
  rw [WithLp.toLp_smul, norm_smul]

omit [DecidableEq n] in
lemma nv_nonneg (v : n → ℂ) : 0 ≤ nv v := norm_nonneg _

omit [DecidableEq n] in
lemma nv_sq (v : n → ℂ) : nv v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [QD.Lib.MatrixBasics.star_dotProduct_self, Complex.ofReal_re, nv, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

omit [DecidableEq n] in
/-- `re (v^* Aᴴ A v) = ‖A v‖²`. -/
lemma re_form_conjTranspose_mul_self (A : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = nv (A *ᵥ v) ^ 2 := by
  rw [nv_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- The eigenvalues of `Aᴴ A` are the values `‖A vᵢ‖²` on an orthonormal eigenbasis. -/
lemma eigenvalues_eq_nv_sq (A : Matrix n n ℂ) (i : n) :
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i =
      nv (A *ᵥ ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i).ofLp) ^ 2 := by
  rw [Matrix.IsHermitian.eigenvalues_eq, ← re_form_conjTranspose_mul_self]
  rfl

lemma nv_eigenvectorBasis (A : Matrix n n ℂ) (i : n) :
    nv ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i).ofLp = 1 := by
  unfold nv
  rw [WithLp.toLp_ofLp]
  exact ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis).orthonormal.1 i

/-- `|det A|² = ∏ λᵢ(Aᴴ A)`. -/
lemma norm_det_sq (A : Matrix n n ℂ) :
    ‖A.det‖ ^ 2 = ∏ i, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  have h := (Matrix.isHermitian_conjTranspose_mul_self A).det_eq_prod_eigenvalues
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at h
  have h2 : (star A.det * A.det) = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have h3 : ((‖A.det‖ ^ 2 : ℝ) : ℂ) =
      ((∏ i, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i : ℝ) : ℂ) := by
    rw [← h2, h]
    push_cast
    rfl
  exact_mod_cast h3

lemma eigenvalues_nonneg (A : Matrix n n ℂ) (i : n) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  rw [eigenvalues_eq_nv_sq]
  positivity

/-- A lower bound `c ‖v‖ ≤ ‖A v‖` gives `c^N ≤ |det A|`. -/
lemma pow_le_norm_det {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, c * nv v ≤ nv (A *ᵥ v)) :
    c ^ Fintype.card n ≤ ‖A.det‖ := by
  have hsq : (c ^ Fintype.card n) ^ 2 ≤ ‖A.det‖ ^ 2 := by
    rw [norm_det_sq, ← pow_mul, mul_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg c) fun i _ => ?_
    rw [eigenvalues_eq_nv_sq]
    have := h ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i).ofLp
    rw [nv_eigenvectorBasis, mul_one] at this
    exact pow_le_pow_left₀ hc this 2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- An upper bound `‖A v‖ ≤ c ‖v‖` gives `|det A| ≤ c^N`. -/
lemma norm_det_le_pow {A : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, nv (A *ᵥ v) ≤ c * nv v) :
    ‖A.det‖ ≤ c ^ Fintype.card n := by
  have hsq : ‖A.det‖ ^ 2 ≤ (c ^ Fintype.card n) ^ 2 := by
    rw [norm_det_sq, ← pow_mul, mul_comm, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => eigenvalues_nonneg A i) fun i _ => ?_
    rw [eigenvalues_eq_nv_sq]
    have := h ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i).ofLp
    rw [nv_eigenvectorBasis, mul_one] at this
    exact pow_le_pow_left₀ (nv_nonneg _) this 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- An upper bound `‖A v‖ ≤ c ‖v‖` with `c ≥ 1` gives `ς(A) ≤ c^N`. -/
lemma varsigma_le_pow {A : Matrix n n ℂ} {c : ℝ} (hc : 1 ≤ c) (h : ∀ v, nv (A *ᵥ v) ≤ c * nv v) :
    varsigma A ≤ c ^ Fintype.card n := by
  rw [varsigma, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (le_max_left _ _)) fun i _ => max_le hc ?_
  rw [eigenvalues_eq_nv_sq, Real.sqrt_sq (nv_nonneg _)]
  have := h ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i).ofLp
  rwa [nv_eigenvectorBasis, mul_one] at this

lemma one_le_varsigma (A : Matrix n n ℂ) : 1 ≤ varsigma A :=
  Finset.one_le_prod₀ fun _ _ => le_max_left _ _

lemma varsigma_pos (A : Matrix n n ℂ) : 0 < varsigma A :=
  zero_lt_one.trans_le (one_le_varsigma A)

/-- `ς` of a diagonal matrix. -/
lemma varsigma_diagonal (d : n → ℂ) : varsigma (Matrix.diagonal d) = ∏ a, max 1 ‖d a‖ := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self (Matrix.diagonal d)
  have hD : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = Matrix.diagonal fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hc := hH.charpoly_eq
  have hc' := Matrix.charpoly_diagonal fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ)
  rw [← hD, hc] at hc'
  replace hc := hc'.symm
  have hroots : (Finset.univ.val.map fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ)) =
      Finset.univ.val.map fun i => ((hH.eigenvalues i : ℝ) : ℂ) := by
    have h1 := congrArg Polynomial.roots hc
    have e : ∀ f : n → ℂ, (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (f i)) =
        (Finset.univ.val.map f).map fun z => Polynomial.X - Polynomial.C z := fun f => by rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, e, e, Polynomial.roots_multiset_prod_X_sub_C,
      Polynomial.roots_multiset_prod_X_sub_C] at h1
    exact h1
  set f : ℂ → ℝ := fun z => max 1 √z.re with hf
  have h2 := congrArg (fun s => (s.map f).prod) hroots
  simp only [Multiset.map_map] at h2
  rw [varsigma]
  change ∏ i, max 1 √(hH.eigenvalues i) = _
  have e1 : ∏ i, max 1 √(hH.eigenvalues i) = (Finset.univ.val.map (f ∘ fun i => ((hH.eigenvalues i : ℝ) : ℂ))).prod := by
    rw [Finset.prod_eq_multiset_prod]
    congr 1
  have e2 : ∏ a, max 1 ‖d a‖ = (Finset.univ.val.map (f ∘ fun a => ((‖d a‖ ^ 2 : ℝ) : ℂ))).prod := by
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [hf, Function.comp_apply, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  rw [e1, e2]
  exact h2.symm

/-- For Hermitian `A`, `|det(A - z)| = ∏ |z - λᵢ|`. -/
lemma norm_det_sub_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ) :
    ‖(A - z • (1 : Matrix n n ℂ)).det‖ = ∏ i, ‖z - (hA.eigenvalues i : ℂ)‖ := by
  have h := Matrix.eval_charpoly A z
  rw [hA.charpoly_eq, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have h2 : A - z • (1 : Matrix n n ℂ) = -(Matrix.scalar n z - A) := by
    rw [Matrix.scalar_apply, neg_sub, Matrix.smul_one_eq_diagonal]
  rw [h2, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← h, norm_prod]
  rfl

/-- For Hermitian `A` and real `t`, `|det A| ≤ |det(A - i t)|`. -/
lemma norm_det_le_norm_det_sub_I {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ‖A.det‖ ≤ ‖(A - ((Complex.I * t : ℂ)) • (1 : Matrix n n ℂ)).det‖ := by
  have h0 := norm_det_sub_smul hA 0
  rw [zero_smul, sub_zero] at h0
  rw [h0, norm_det_sub_smul hA]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have : Complex.I * t - (hA.eigenvalues i : ℂ) = ⟨-hA.eigenvalues i, t⟩ := by
    apply Complex.ext <;> simp
  rw [this, Complex.norm_def, Complex.normSq_mk]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_abs (hA.eigenvalues i), sq_nonneg t]

end QD.M5Block
