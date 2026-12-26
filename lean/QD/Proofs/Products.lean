module

public import QD.Statements.M5.Products
public import QD.Statements.M5.M5ImaginaryClaim
public import QD.Statements.Background.ExteriorPowerFormula
public import QD.Lib.SingularEig
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

/-!
# Proof of `QD.Products.Stmt` (Proposition 9.3, proposition 9.3)

proof of Proposition 9.3. The first assertion compresses `Z` to the spectral subspace of `Im Z` above one. The second
is Horn's inequality applied to `Im Y = (RY)^*(RY)` with `Γ = R^*R`.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.Products

section First

variable {n : Type} [Fintype n] [DecidableEq n]

lemma one_le_norm_det_add_I {k : Type*} [Fintype k] [DecidableEq k] {K : Matrix k k ℂ} (hK : K.IsHermitian) :
    1 ≤ ‖(K + Complex.I • (1 : Matrix k k ℂ)).det‖ := by
  have h : K + Complex.I • (1 : Matrix k k ℂ) = -(Matrix.scalar k (-Complex.I) - K) := by
    rw [neg_sub, map_neg, sub_neg_eq_add, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h, Matrix.det_neg, ← Matrix.eval_charpoly, hK.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, norm_prod]
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun j _ => ?_
  have := Complex.abs_im_le_norm (-Complex.I - (hK.eigenvalues j : ℂ))
  simpa using this

/-- `ς` of a positive semidefinite matrix is the product of `max 1` of its eigenvalues. -/
lemma varsigma_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    varsigma A = ∏ i, max 1 (hA.1.eigenvalues i) := by
  set h := Matrix.isHermitian_conjTranspose_mul_self A
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set a := hA.1.eigenvalues with ha
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * star U := by
    conv_lhs => rw [hA.1.spectral_theorem]
    rfl
  have hsq : Aᴴ * A = U * Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) * star U := by
    rw [hA.1.eq]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    simp [sq]
  have hc : (Aᴴ * A).charpoly = (Matrix.diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ))).charpoly := by
    rw [hsq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)] at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have := congrArg (fun s => (s.map fun x : ℂ => max 1 √x.re).prod) hr
  simp only [Multiset.map_map, Function.comp_def, Complex.coe_algebraMap, Complex.ofReal_re] at this
  unfold varsigma
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  refine this.symm.trans (congrArg _ (Multiset.map_congr rfl fun i _ => ?_))
  rw [Real.sqrt_sq (ha ▸ hA.eigenvalues_nonneg i)]

theorem varsigma_matImPart_le (hE : QD.ExteriorPowerFormula.Stmt) (Z : Matrix n n ℂ) (hZ : (matImPart Z).PosSemidef) :
    varsigma (matImPart Z) ≤ varsigma Z := by
  set A := matImPart Z with hAdef
  set U : Matrix n n ℂ := (hZ.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set a := hZ.1.eigenvalues with ha
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  set S : Finset n := Finset.univ.filter fun i => 1 < a i with hS
  set f : Fin S.card → n := fun x => (S.equivFin.symm x).1 with hf
  have hfinj : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have haf : ∀ x, 0 < a (f x) := fun x => by
    have := (Finset.mem_filter.1 (S.equivFin.symm x).2).2
    exact zero_lt_one.trans this
  set V : Matrix n (Fin S.card) ℂ := U.submatrix id f with hV
  have hcomp : ∀ X : Matrix n n ℂ, Vᴴ * X * V = (star U * X * U).submatrix f f := fun X => rfl
  have hVV : Vᴴ * V = 1 := by
    have h1 : Vᴴ * V = (star U * U).submatrix f f := rfl
    rw [h1, hU, Matrix.submatrix_one _ hfinj]
  have hUAU : star U * A * U = Matrix.diagonal (fun i => (a i : ℂ)) := by
    have := hZ.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hVAV : Vᴴ * A * V = Matrix.diagonal (fun x => (a (f x) : ℂ)) := by
    rw [hcomp, hUAU, Matrix.submatrix_diagonal _ _ hfinj]
    rfl
  set H : Matrix n n ℂ := (2 : ℂ)⁻¹ • (Z + Zᴴ) with hH
  have hHh : H.IsHermitian := by
    rw [Matrix.IsHermitian, hH, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    simp
  have hZHA : Z = H + Complex.I • A := by
    have h2 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
    rw [hH, hAdef, matImPart, smul_smul, h2]
    module
  clear_value H
  set D : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.diagonal (fun x => (√(a (f x)) : ℂ)) with hD
  set E : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.diagonal (fun x => ((√(a (f x)))⁻¹ : ℂ)) with hE'
  have hne : ∀ x, (√(a (f x)) : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (Real.sqrt_pos.2 (haf x)).ne'
  have hDE : D * E = 1 := by
    rw [hD, hE', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun x => mul_inv_cancel₀ (hne x))
  have hED : E * D = 1 := mul_eq_one_comm.1 hDE
  have hDD : D * D = Matrix.diagonal (fun x => (a (f x) : ℂ)) := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun x => ?_)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (haf x).le]
  set K : Matrix (Fin S.card) (Fin S.card) ℂ := E * (Vᴴ * H * V) * E with hK
  have hKh : K.IsHermitian := by
    have hEh : Eᴴ = E := by
      rw [hE', Matrix.diagonal_conjTranspose]
      refine congrArg _ (funext fun x => ?_)
      simp
    have := Matrix.isHermitian_conjTranspose_mul_mul E (Matrix.isHermitian_conjTranspose_mul_mul V hHh)
    rwa [hEh] at this
  have hfac : Vᴴ * Z * V = D * (K + Complex.I • 1) * D := by
    have h1 : D * K * D = Vᴴ * H * V := by
      rw [hK]
      simp only [Matrix.mul_assoc]
      rw [hED, Matrix.mul_one, ← Matrix.mul_assoc D E, hDE, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hDD, ← hVAV]
    have h2 : Vᴴ * Z * V = Vᴴ * (H + Complex.I • A) * V := by rw [← hZHA]
    rw [h2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdet : (Vᴴ * Z * V).det = (∏ x, (a (f x) : ℂ)) * (K + Complex.I • 1).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDD, Matrix.det_diagonal]
  have hprod : varsigma A = ∏ x, a (f x) := by
    rw [varsigma_posSemidef hZ, ← ha]
    have h1 : ∏ i, max 1 (a i) = ∏ i ∈ S, a i := by
      rw [hS, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · exact max_eq_right h.le
      · exact max_eq_left (not_lt.1 h)
    rw [h1, ← Finset.prod_coe_sort S]
    exact (Equiv.prod_comp S.equivFin.symm fun i : S => a i).symm
  have hW := (hE n n n).2.1 S.card Z V V hVV hVV
  refine le_trans ?_ (hW.trans (((hE n n n).2.2.2 Z).1 S.card))
  rw [hdet, norm_mul, norm_prod, hprod]
  have h1 : ∏ x, ‖(a (f x) : ℂ)‖ = ∏ x, a (f x) :=
    Finset.prod_congr rfl fun x _ => Complex.norm_of_nonneg (haf x).le
  rw [h1]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun x _ => (haf x).le) (one_le_norm_det_add_I hKh)

end First

/-- `λ_{j+1}(ZᴴZ) = s_{j+1}(Z)²` in the notation of §9. -/
lemma eigDesc_conjTranspose_mul_self {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (Z : Matrix m l ℂ) (j : ℕ) (hj : j < Fintype.card l) :
    eigDesc (Zᴴ * Z) (j + 1) = (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  have h : (Zᴴ * Z).IsHermitian ∧ 1 ≤ j + 1 ∧ j + 1 ≤ Fintype.card l :=
    ⟨Matrix.isHermitian_conjTranspose_mul_self Z, by omega, by omega⟩
  unfold eigDesc
  rw [dite_eq_left h]
  exact QD.Lib.SingularEig.eigenvalues₀_eq_sq Z ⟨j, hj⟩

open scoped MatrixOrder in
/-- The second half of the proposition. -/
theorem prod_eigDesc_le
    (hIm : QD.M5ImaginaryClaim.Stmt) (hE : QD.ExteriorPowerFormula.Stmt) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (z : ℂ) (hz : 0 < z.im) (I : Finset ι) (k : ℕ) (hk : k ≤ I.card) :
    ∏ j ∈ Finset.Icc 1 k, eigDesc (matImPart (compressedResolvent H z I)) j ≤
      varsigma (compressedResolvent H z I) ^ 2 * ∏ j ∈ Finset.Icc 1 k, eigDesc (compressionGamma H z I) j := by
  obtain ⟨-, -, -, -, hpos, hImY, -⟩ := hIm.1 ι H hH z hz I
  set Y := compressedResolvent H z I
  set Γ := compressionGamma H z I
  have hΓ : Γ.PosSemidef := by
    have h1 : (((z.im : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by exact_mod_cast hz.le)
    simpa using hpos.add h1
  obtain ⟨R, hR⟩ : ∃ R : Matrix I I ℂ, Γ = Rᴴ * R := by
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hΓ.nonneg
  have hY : matImPart Y = (R * Y)ᴴ * (R * Y) := by
    rw [hImY, hR, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hprod : ∀ M : Matrix I I ℂ, ∏ j ∈ Finset.Icc 1 k, eigDesc (Mᴴ * M) j =
      (∏ j ∈ Finset.range k, (Matrix.toEuclideanLin M).singularValues j) ^ 2 := by
    intro M
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, ← Finset.prod_pow, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [add_comm 1 j, eigDesc_conjTranspose_mul_self M j]
    rw [Fintype.card_coe]
    exact (Finset.mem_range.1 hj).trans_le hk
  have hnn : ∀ M : Matrix I I ℂ, 0 ≤ ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin M).singularValues j := fun M =>
    Finset.prod_nonneg fun j _ => LinearMap.singularValues_nonneg _ j
  rw [hY, hprod, hR, hprod, ← mul_pow]
  refine pow_le_pow_left₀ (hnn _) (((hE I I I).1 k R Y).trans ?_) 2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (((hE I I I).2.2.2 Y).1 k) (hnn R)

theorem proof : QD.M5ImaginaryClaim.Stmt → QD.ExteriorPowerFormula.Stmt → QD.Products.Stmt :=
  fun hIm hE => ⟨fun _ _ _ Z hZ => varsigma_matImPart_le hE Z hZ,
    fun ι _ _ H hH z hz I k _ hk => prod_eigDesc_le hIm hE ι H hH z hz I k hk⟩

end QD.Products
