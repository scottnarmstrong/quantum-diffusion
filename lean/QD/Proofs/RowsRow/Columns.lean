module

public import QD.Defs.M13.Rows
public import QD.Lib.ColumnWeight
public import QD.Lib.MatImPart
public import QD.Lib.MatrixNorms
public import QD.Lib.PersistShared2
public import QD.Lib.ShiftedArg
public import QD.Lib.Walk

/-!
# Lemma 18.4: the two columns at one site

The column bounds of Proposition 11.7 at the upper parameter are passed to the form
`U(ψ) = 1` and the weight `w` at the real reference `E`, through the comparison `‖(G_{s_J}(z) - G_{s_J}(E))_{xy}‖ ≤ δ`
of Lemma 18.3.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.RowsRow

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `p_x = ‖P_x G ψ‖²`. -/
noncomputable def mass (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Λ × Fin M → ℂ) (x : Λ) : ℝ :=
  ∑ a : Fin M, ‖(G *ᵥ ψ) (x, a)‖ ^ 2

lemma mass_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ψ : Λ × Fin M → ℂ) (x : Λ) : 0 ≤ mass G ψ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The column bounds of Proposition 11.7 for the column family of `G'`, with the initial resolvent `G₀` and its trace
field
`g₀`, the constant `C`, the length `h` and orders up to `Q`. -/
def ColBound (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (C h : ℝ) (Q : ℕ) : Prop :=
  ∀ y : Λ, ∀ φ : Fin M → ℂ, M3.IsUnitVec φ →
    ∑ x, M3.columnWeight G' y φ x ^ 2 ≤ C * h * M4.testU G₀ y φ ^ 2 ∧
    ∀ q : ℕ, q ≤ Q →
      ∑ x, M7.columnWeightW S g₀ G₀ x * (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * M3.columnWeight G' y φ x ≤
        C * h ^ 2 * M4.testU G₀ y φ

/-! ### The positive branch -/

/-- At a positive branch `Im G ⪰ 0`. -/
lemma posSemidef_im_branch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {g : Λ → ℂ} (h : IsPositiveBranch H S s E g) :
    (matImPart (shiftedResolvent H S s (E : ℂ) g)).PosSemidef := by
  obtain ⟨hs, hsol, hpos, -⟩ := h
  set A := shiftedArg H S s (E : ℂ) g with hA
  have hD : -matImPart A = orbDiag (fun x => (((1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)) := by
    have h1 := QD.Lib.ShiftedArg.arg_sub_conj H hH S s (E : ℂ) g
    rw [← hA] at h1
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [matImPart, h1, smul_smul, mul_neg, inv_mul_cancel₀ hI, neg_smul, one_smul, neg_neg]
    simp only [Complex.ofReal_im, zero_add]
  have hP : (-matImPart A).PosSemidef := by
    rw [hD]
    exact Matrix.PosSemidef.diagonal fun p =>
      Complex.zero_le_real.2 (mul_nonneg (by linarith) (hpos p.1).le)
  change (matImPart A⁻¹).PosSemidef
  rw [QD.Lib.PersistShared2.matImPart_inv hsol.1]
  exact hP.conjTranspose_mul_mul_same _

/-! ### Comparison of the initial data -/

section Compare

variable {G₀ GE : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {δ : ℝ}

lemma norm_im_block_sub_le (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (y : Λ) :
    ‖matImPart (block G₀ y y) - matImPart (block GE y y)‖ ≤ δ := by
  have e : matImPart (block G₀ y y) - matImPart (block GE y y) = matImPart (block (G₀ - GE) y y) := by
    ext a b
    simp only [matImPart, block, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, star_sub,
      smul_eq_mul]
    ring
  rw [e]
  exact (QD.Lib.MatImPart.norm_matImPart_le _).trans (hcl y y)

/-- `‖Im (G₀)_{yy}‖ ≤ u^E_y`. -/
lemma norm_im_block_le (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (hδ : δ ≤ 1) (y : Λ) :
    ‖matImPart (block G₀ y y)‖ ≤ M7.columnWeightU GE y := by
  have h1 := norm_le_norm_add_norm_sub' (matImPart (block G₀ y y)) (matImPart (block GE y y))
  have h2 := norm_im_block_sub_le hcl y
  have e : M7.columnWeightU GE y = 1 + ‖matImPart (block GE y y)‖ := rfl
  linarith

lemma columnWeightU_le_add (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (y : Λ) :
    M7.columnWeightU GE y ≤ M7.columnWeightU G₀ y + δ := by
  have h1 := norm_le_norm_add_norm_sub (matImPart (block G₀ y y)) (matImPart (block GE y y))
  have h2 := norm_im_block_sub_le hcl y
  have e : M7.columnWeightU GE y = 1 + ‖matImPart (block GE y y)‖ := rfl
  have e0 : M7.columnWeightU G₀ y = 1 + ‖matImPart (block G₀ y y)‖ := rfl
  linarith

lemma one_le_columnWeightU (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : 1 ≤ M7.columnWeightU G y :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The trace fields are `δ` close. -/
lemma abs_im_siteTrace_sub_le (hM : 1 ≤ M) (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (x : Λ) :
    |(siteTrace G₀ x).im - (siteTrace GE x).im| ≤ δ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ‖siteTrace G₀ x - siteTrace GE x‖ ≤ δ := by
    unfold siteTrace
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hM0]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ a : Fin M, ‖G₀ (x, a) (x, a) - GE (x, a) (x, a)‖ ≤ δ := fun a =>
      (QD.Lib.Walk.norm_entry_le_norm (block (G₀ - GE) x x) a a).trans (hcl x x)
    refine (Finset.sum_le_sum fun a _ => h2 a).trans_eq ?_
    simp
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans h1

end Compare

/-! ### The weights -/

section Weight

variable {S : Matrix Λ Λ ℝ} {gz gE : Λ → ℂ} {G₀ GE : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {δ : ℝ}

lemma mulVec_le_add (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) {f g : Λ → ℝ} {c : ℝ}
    (h : ∀ y, f y ≤ g y + c) (x : Λ) : (S *ᵥ f) x ≤ (S *ᵥ g) x + c := by
  have e : (S *ᵥ g) x + c = ∑ y, S x y * (g y + c) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow x, one_mul]
    rfl
  rw [e]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hS x y)

lemma one_add_mulVec_columnWeightU_le (hE : ∀ x, 0 ≤ (S *ᵥ fun y => (gE y).im) x) (x : Λ) :
    1 + (S *ᵥ M7.columnWeightU GE) x ≤ M7.columnWeightW S gE GE x := by
  have h1 := one_le_columnWeightU GE x
  have h2 := hE x
  unfold M7.columnWeightW
  linarith

lemma one_le_columnWeightW (hS : ∀ x y, 0 ≤ S x y) (hE : ∀ x, 0 ≤ (S *ᵥ fun y => (gE y).im) x) (x : Λ) :
    1 ≤ M7.columnWeightW S gE GE x := by
  refine le_trans (le_add_of_nonneg_right ?_) (one_add_mulVec_columnWeightU_le hE x)
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (zero_le_one.trans (one_le_columnWeightU GE y))

/-- `1 ≤ W^z` and `w ≤ 4 W^z`. -/
lemma weight_compare (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) (hE : ∀ x, 0 ≤ (S *ᵥ fun y => (gE y).im) x)
    (hg : ∀ x, |(gz x).im - (gE x).im| ≤ δ) (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (hδ : δ ≤ 1)
    (x : Λ) : 1 ≤ M7.columnWeightW S gz G₀ x ∧ M7.columnWeightW S gE GE x ≤ 4 * M7.columnWeightW S gz G₀ x := by
  have h1 : (S *ᵥ fun y => (gE y).im) x ≤ (S *ᵥ fun y => (gz y).im) x + δ :=
    mulVec_le_add hS hrow (fun y => by linarith [(abs_le.1 (hg y)).1]) x
  have h2 : M7.columnWeightU GE x ≤ M7.columnWeightU G₀ x + δ := columnWeightU_le_add hcl x
  have h3 : (S *ᵥ M7.columnWeightU GE) x ≤ (S *ᵥ M7.columnWeightU G₀) x + δ :=
    mulVec_le_add hS hrow (fun y => columnWeightU_le_add hcl y) x
  have h4 : 1 ≤ M7.columnWeightU G₀ x := one_le_columnWeightU G₀ x
  have h5 : 1 ≤ (S *ᵥ M7.columnWeightU G₀) x := by
    refine (hrow x).symm.le.trans (Finset.sum_le_sum fun y _ => ?_)
    exact le_mul_of_one_le_right (hS x y) (one_le_columnWeightU G₀ y)
  have h6 := hE x
  unfold M7.columnWeightW
  constructor <;> linarith

end Weight

/-! ### Vectors at one site -/

lemma mulVec_at_site (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) (ψ : Λ × Fin M → ℂ)
    (hψ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ a = 0) (x : Λ) (a : Fin M) :
    (G *ᵥ ψ) (x, a) = (block G x y *ᵥ fun o => ψ (y, o)) a := by
  change ∑ p : Λ × Fin M, G (x, a) p * ψ p = ∑ o : Fin M, G (x, a) (y, o) * ψ (y, o)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun o _ => by rw [hψ (x', o) hx', mul_zero]
  · simp

lemma dotProduct_at_site (y : Λ) (ψ v : Λ × Fin M → ℂ) (hψ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ a = 0) :
    star ψ ⬝ᵥ v = star (fun o => ψ (y, o)) ⬝ᵥ fun o => v (y, o) := by
  change ∑ p : Λ × Fin M, star (ψ p) * v p = ∑ o : Fin M, star (ψ (y, o)) * v (y, o)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun o _ => by rw [hψ (x', o) hx', star_zero, zero_mul]
  · simp

lemma norm_dotProduct_mulVec_le (A : Matrix (Fin M) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ‖star φ ⬝ᵥ (A *ᵥ φ)‖ ≤ ‖A‖ * ∑ o, ‖φ o‖ ^ 2 := by
  have h0 : 0 ≤ ∑ o, ‖φ o‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖star φ ⬝ᵥ (A *ᵥ φ)‖ ≤ ∑ o, ‖φ o‖ * ‖(A *ᵥ φ) o‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun o _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  have h2 := Real.sqrt_le_sqrt (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A φ)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
  refine (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm, Real.mul_self_sqrt h0]

/-! ### The column of an input with `U(ψ) = 1` -/

/-- An input at `y` with `U(ψ) = 1` is `t φ` for a unit vector `φ`, with `|t² U_z(φ)| ≤ 1`. -/
lemma unit_data {GE G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J δ : ℝ} (hPSD : (matImPart GE).PosSemidef)
    (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (hJ : 0 < J) (hδ : δ ≤ J ^ (-(1 / 10 ^ 10 : ℝ)))
    (y : Λ) (ψ : Λ × Fin M → ℂ) (hψ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ a = 0) (hU : rowForm J GE ψ = 1) :
    ∃ t : ℝ, ∃ φ : Fin M → ℂ, M3.IsUnitVec φ ∧ |t ^ 2 * M4.testU G₀ y φ| ≤ 1 ∧
      ∀ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ), mass G ψ x = t ^ 2 * M3.columnWeight G y φ x := by
  set v : Fin M → ℂ := fun o => ψ (y, o) with hv
  set N : ℝ := ∑ o, ‖v o‖ ^ 2 with hN
  have hblock : ∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, block (matImPart Z) y y = matImPart (block Z y y) :=
    fun Z => rfl
  have hquad : star ψ ⬝ᵥ (matImPart GE *ᵥ ψ) = star v ⬝ᵥ (matImPart (block GE y y) *ᵥ v) := by
    rw [dotProduct_at_site y ψ _ hψ, ← hblock]
    congr 1
    funext o
    exact mulVec_at_site _ y ψ hψ y o
  have hnorm : (star ψ ⬝ᵥ ψ).re = N := by
    rw [dotProduct_at_site y ψ _ hψ, hN, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  set QE : ℝ := (star v ⬝ᵥ (matImPart (block GE y y) *ᵥ v)).re with hQE
  have hQ0 : 0 ≤ QE := by
    rw [hQE, ← hquad]
    exact (Complex.nonneg_iff.1 (hPSD.dotProduct_mulVec_nonneg ψ)).1
  have hU' : QE + J ^ (-(1 / 10 ^ 10 : ℝ)) * N = 1 := by
    rw [rowForm, hquad, hnorm] at hU
    exact hU
  have hN0 : 0 < N := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_
    have hv0 : v = 0 := by
      funext o
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm o (Finset.mem_univ _)
      simpa using this
    rw [hQE, hv0, ← h0] at hU'
    simp at hU'
  set t : ℝ := √N with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hN0
  have ht2 : t ^ 2 = N := Real.sq_sqrt hN0.le
  set φ : Fin M → ℂ := ((t⁻¹ : ℝ) : ℂ) • v with hφ
  have hnφ : ∀ z : ℂ, ‖((t⁻¹ : ℝ) : ℂ) * z‖ ^ 2 = (t ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), mul_pow, inv_pow]
  have hunit : M3.IsUnitVec φ := by
    unfold M3.IsUnitVec M3.euclidNormSq
    simp only [hφ, Pi.smul_apply, smul_eq_mul, hnφ, ← Finset.mul_sum, ← hN, ht2]
    exact inv_mul_cancel₀ hN0.ne'
  have hmass : ∀ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ),
      mass G ψ x = t ^ 2 * M3.columnWeight G y φ x := by
    intro G x
    unfold mass M3.columnWeight M3.euclidNormSq
    simp only [mulVec_at_site G y ψ hψ, ← hv, hφ, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hnφ,
      ← Finset.mul_sum]
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 ht0.ne')]
  set Q0 : ℝ := (star v ⬝ᵥ (matImPart (block G₀ y y) *ᵥ v)).re with hQ0def
  have hUφ : t ^ 2 * M4.testU G₀ y φ = Q0 := by
    have h1 : star φ = ((t⁻¹ : ℝ) : ℂ) • star v := by
      rw [hφ, star_smul, Complex.star_def, Complex.conj_ofReal]
    unfold M4.testU
    rw [h1, hφ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hQ0def]
    field_simp
  refine ⟨t, φ, hunit, ?_, hmass⟩
  rw [hUφ]
  have hd : |Q0 - QE| ≤ J ^ (-(1 / 10 ^ 10 : ℝ)) * N := by
    have h1 : Q0 - QE = (star v ⬝ᵥ ((matImPart (block G₀ y y) - matImPart (block GE y y)) *ᵥ v)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [h1]
    refine (Complex.abs_re_le_norm _).trans ((norm_dotProduct_mulVec_le _ v).trans ?_)
    exact mul_le_mul_of_nonneg_right ((norm_im_block_sub_le hcl y).trans hδ) hN0.le
  have h2 : 0 ≤ J ^ (-(1 / 10 ^ 10 : ℝ)) * N := mul_nonneg (Real.rpow_nonneg hJ.le _) hN0.le
  obtain ⟨h3, h4⟩ := abs_le.1 hd
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The two column bounds for an input with `U(ψ) = 1`, in the weight `w` at `E`. -/
lemma input_bounds {S : Matrix Λ Λ ℝ} {gz gE : Λ → ℂ} {G₀ GE G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {J δ C D h : ℝ} {Q : ℕ} (hcol : ColBound S gz G₀ G' C h Q) (hCD : |C| ≤ D) (hh : 0 ≤ h)
    (hW : ∀ x, 1 ≤ M7.columnWeightW S gz G₀ x ∧ M7.columnWeightW S gE GE x ≤ 4 * M7.columnWeightW S gz G₀ x)
    (hPSD : (matImPart GE).PosSemidef) (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (hJ : 0 < J)
    (hδ : δ ≤ J ^ (-(1 / 10 ^ 10 : ℝ))) (y : Λ) (ψ : Λ × Fin M → ℂ) (hψ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ a = 0)
    (hU : rowForm J GE ψ = 1) :
    ∑ x, mass G' ψ x ^ 2 ≤ D * h ∧
      ∀ q : ℕ, q ≤ Q →
        ∑ x, M7.columnWeightW S gE GE x * (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * mass G' ψ x ≤ 4 * D * h ^ 2 := by
  obtain ⟨t, φ, hφ, htU, hmass⟩ := unit_data hPSD hcl hJ hδ y ψ hψ hU
  obtain ⟨h2, hq⟩ := hcol y φ hφ
  have hD : 0 ≤ D := (abs_nonneg _).trans hCD
  set U := M4.testU G₀ y φ with hUdef
  constructor
  · have e : ∑ x, mass G' ψ x ^ 2 = (t ^ 2) ^ 2 * ∑ x, M3.columnWeight G' y φ x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hmass, mul_pow]
    have hsq : (t ^ 2 * U) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 htU
    rw [e]
    calc (t ^ 2) ^ 2 * ∑ x, M3.columnWeight G' y φ x ^ 2 ≤ (t ^ 2) ^ 2 * (C * h * U ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = C * h * (t ^ 2 * U) ^ 2 := by ring
      _ ≤ D * h * 1 := mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self C).trans hCD) hh) hsq
          (sq_nonneg _) (mul_nonneg hD hh)
      _ = D * h := mul_one _
  · intro q hqQ
    have hp : ∀ x : Λ, 0 ≤ (1 + (supDist x.1 y.1 : ℝ) / h) ^ q := fun x =>
      pow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hh)) _
    have hle : ∑ x, M7.columnWeightW S gE GE x * (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * mass G' ψ x ≤
        4 * t ^ 2 * ∑ x, M7.columnWeightW S gz G₀ x * (1 + (supDist x.1 y.1 : ℝ) / h) ^ q *
          M3.columnWeight G' y φ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW x).2 (hp x))
        (mass_nonneg G' ψ x)).trans_eq ?_
      rw [hmass]
      ring
    have hCU : C * h ^ 2 * (t ^ 2 * U) ≤ D * h ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hCD (sq_nonneg h)) htU (abs_nonneg _)
        (mul_nonneg hD (sq_nonneg h))).trans_eq (mul_one _)
    calc _ ≤ 4 * t ^ 2 * (C * h ^ 2 * U) :=
          hle.trans (mul_le_mul_of_nonneg_left (hq q hqQ) (mul_nonneg (by norm_num) (sq_nonneg _)))
      _ = 4 * (C * h ^ 2 * (t ^ 2 * U)) := by ring
      _ ≤ 4 * D * h ^ 2 := by linarith

/-- The column bound at the basis vector `e_{y,o}`, without weight: `∑_x (1 + |x - y|/h)^q p_x ≤ D h² u^E_y`. -/
lemma basis_column_le {S : Matrix Λ Λ ℝ} {gz : Λ → ℂ} {G₀ GE G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {δ C D h : ℝ} {Q : ℕ} (hcol : ColBound S gz G₀ G' C h Q) (hCD : |C| ≤ D) (hh : 0 ≤ h)
    (hW : ∀ x, 1 ≤ M7.columnWeightW S gz G₀ x) (hcl : ∀ x y : Λ, matOpNorm (block (G₀ - GE) x y) ≤ δ) (hδ : δ ≤ 1)
    (y : Λ) (o : Fin M) (q : ℕ) (hq : q ≤ Q) :
    ∑ x, (1 + (supDist x.1 y.1 : ℝ) / h) ^ q * (∑ a, ‖G' (x, a) (y, o)‖ ^ 2) ≤
      D * h ^ 2 * M7.columnWeightU GE y := by
  obtain ⟨-, hb⟩ := hcol y (Pi.single o 1) (QD.Lib.isUnitVec_single o)
  have hD : 0 ≤ D := (abs_nonneg _).trans hCD
  have hU : |M4.testU G₀ y (Pi.single o 1)| ≤ M7.columnWeightU GE y := by
    refine le_trans ?_ (norm_im_block_le hcl hδ y)
    refine (Complex.abs_re_le_norm _).trans ((norm_dotProduct_mulVec_le _ _).trans_eq ?_)
    have h1 : ∑ j, ‖(Pi.single o 1 : Fin M → ℂ) j‖ ^ 2 = 1 := QD.Lib.isUnitVec_single o
    rw [h1, mul_one]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((hb q hq).trans ?_)
  · have hp : 0 ≤ (1 + (supDist x.1 y.1 : ℝ) / h) ^ q :=
      pow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hh)) _
    rw [← QD.Lib.columnWeight_single, mul_assoc]
    refine le_mul_of_one_le_left (mul_nonneg hp ?_) (hW x)
    rw [QD.Lib.columnWeight_single]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCD (sq_nonneg h)) hU (abs_nonneg _) (mul_nonneg hD (sq_nonneg h))

end QD.RowsRow
