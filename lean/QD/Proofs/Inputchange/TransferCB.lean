module

public import QD.Proofs.Inputchange.StepCirc

/-!
# Proposition 12.3: the transfer inverses are conjugation bounded

"The two inverses therefore admit the band approximations of Step 1": here, `(1 + τX(1 - S))⁻¹` and `(1 + τ(1 - S)X)⁻¹`
are conjugation bounded (`CB`) at the slope `J^{-9}/2` with constant `4` once their norms are at most `2`, because the
conjugation defect of `τX(1 - S)` is small (`X = 𝒳(G₁, G₂*)`, defect of `G` from `ConjData`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma conj_mul_conj (κ : ℝ) (o : Λ) (Y Z : Matrix Λ Λ ℂ) :
    wt κ o * (Y * Z) * wt' κ o = (wt κ o * Y * wt' κ o) * (wt κ o * Z * wt' κ o) := by
  have hDD : wt' κ o * wt κ o = 1 := wt'_mul_wt κ o
  calc wt κ o * (Y * Z) * wt' κ o = wt κ o * Y * (wt' κ o * wt κ o) * Z * wt' κ o := by
        rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The conjugation defect of a product. -/
lemma defect_mul (κ : ℝ) (o : Λ) (Y Z : Matrix Λ Λ ℂ) :
    ‖wt κ o * (Y * Z) * wt' κ o - Y * Z‖ ≤
      ‖wt κ o * Y * wt' κ o - Y‖ * ‖wt κ o * Z * wt' κ o‖ + ‖Y‖ * ‖wt κ o * Z * wt' κ o - Z‖ := by
  have e : wt κ o * (Y * Z) * wt' κ o - Y * Z =
      (wt κ o * Y * wt' κ o - Y) * (wt κ o * Z * wt' κ o) + Y * (wt κ o * Z * wt' κ o - Z) := by
    rw [conj_mul_conj, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

lemma wt_transpose (κ : ℝ) (o : Λ) : (wt κ o)ᵀ = wt κ o := by
  rw [wt_eq, Matrix.diagonal_transpose]

lemma wt'_transpose (κ : ℝ) (o : Λ) : (wt' κ o)ᵀ = wt' κ o := by
  rw [wt'_eq, Matrix.diagonal_transpose]

lemma conj'_transpose (κ : ℝ) (o : Λ) (Y : Matrix Λ Λ ℂ) :
    wt' κ o * Y * wt κ o = (wt κ o * Yᵀ * wt' κ o)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, wt_transpose, wt'_transpose,
    Matrix.mul_assoc]

lemma conj_inv (κ : ℝ) (o : Λ) {A : Matrix Λ Λ ℂ} (hA : IsUnit A) :
    wt κ o * A⁻¹ * wt' κ o = (wt κ o * A * wt' κ o)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hDD : wt' κ o * wt κ o = 1 := wt'_mul_wt κ o
  have hA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  calc wt κ o * A * wt' κ o * (wt κ o * A⁻¹ * wt' κ o) = wt κ o * (A * (wt' κ o * wt κ o) * A⁻¹) * wt' κ o := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDD, Matrix.mul_one, hA', Matrix.mul_one, wt_mul_wt']

lemma conj_inv_le {A : Matrix Λ Λ ℂ} (hA : IsUnit A) {b : ℝ} (hb0 : 0 < b) (hb : ‖A⁻¹‖ ≤ b) (κ : ℝ) (o : Λ)
    (hd : ‖wt κ o * A * wt' κ o - A‖ ≤ 1 / (2 * b)) : ‖wt κ o * A⁻¹ * wt' κ o‖ ≤ 2 * b := by
  rw [conj_inv κ o hA]
  have e : wt κ o * A * wt' κ o = A + (wt κ o * A * wt' κ o - A) := by abel
  have hu : 1 / (2 * b) * b ≤ 1 / 2 := by
    have : 1 / (2 * b) * b = 1 / 2 := by field_simp
    exact this.le
  rw [e]
  exact (inv_add_facts A _ hA hb hd hu).2.1

/-- An inverse with small conjugation defects (of the matrix and its transpose) is conjugation bounded. -/
lemma cb_inv {A : Matrix Λ Λ ℂ} (hA : IsUnit A) {κ b : ℝ} (hb0 : 0 < b) (hb : ‖A⁻¹‖ ≤ b)
    (h1 : ∀ o, ‖wt κ o * A * wt' κ o - A‖ ≤ 1 / (2 * b)) (h2 : ∀ o, ‖wt κ o * Aᵀ * wt' κ o - Aᵀ‖ ≤ 1 / (2 * b)) :
    CB κ (2 * b) A⁻¹ := CB.of fun o => by
  refine ⟨conj_inv_le hA hb0 hb κ o (h1 o), ?_⟩
  have hAt : IsUnit Aᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det A).1 hA)
  have hbt : ‖(Aᵀ)⁻¹‖ ≤ b := by
    rw [← Matrix.transpose_nonsing_inv]
    exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hb
  rw [conj'_transpose, Matrix.transpose_nonsing_inv]
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (conj_inv_le hAt hb0 hbt κ o (h2 o))

lemma defect_one_add (κ : ℝ) (o : Λ) (t : ℂ) (P : Matrix Λ Λ ℂ) :
    wt κ o * (1 + t • P) * wt' κ o - (1 + t • P) = t • (wt κ o * P * wt' κ o - P) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, wt_mul_wt', Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

lemma cplx_transpose_walk {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) : (cplx S)ᵀ = cplx S := by
  ext x y
  simp [cplx, hS.symm y x]

section Walk

variable {S : Matrix Λ Λ ℝ} (hS : WalkFacts S) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ2 : Real.exp κ ≤ 2)
include hS hκ hκ1 hκ2

lemma walk_facts' (o : Λ) :
    ‖wt κ o * (1 - cplx S) * wt' κ o‖ ≤ 3 ∧ ‖wt κ o * (1 - cplx S) * wt' κ o - (1 - cplx S)‖ ≤ 4 * κ ∧
      ‖1 - cplx S‖ ≤ 2 := by
  refine ⟨(((cb_one κ).sub ((cb_walk hS hκ).mono hκ2)).left o).trans (by norm_num), ?_, ?_⟩
  · have e : wt κ o * (1 - cplx S) * wt' κ o - (1 - cplx S) = -(wt κ o * cplx S * wt' κ o - cplx S) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, wt_mul_wt']
      abel
    rw [e, norm_neg]
    exact (norm_wt_conj_walk_sub_le hS.range hκ hκ1 o).trans (by nlinarith [hS.norm])
  · exact (norm_sub_le _ _).trans (by linarith [hS.norm, QD.Lib.Approx.norm_one_le (n := Λ)])

/-- The defects of `Y(1 - S)` and `(1 - S)Y`. -/
lemma defect_walk_mul {Y : Matrix Λ Λ ℂ} {a c : ℝ} (ha : 0 ≤ a) (hc : ‖Y‖ ≤ c) (o : Λ)
    (hd : ‖wt κ o * Y * wt' κ o - Y‖ ≤ a) :
    ‖wt κ o * (Y * (1 - cplx S)) * wt' κ o - Y * (1 - cplx S)‖ ≤ 5 * a + 4 * κ * (c + a) ∧
      ‖wt κ o * ((1 - cplx S) * Y) * wt' κ o - (1 - cplx S) * Y‖ ≤ 5 * a + 4 * κ * (c + a) := by
  obtain ⟨w1, w2, w3⟩ := walk_facts' hS hκ hκ1 hκ2 o
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hY : ‖wt κ o * Y * wt' κ o‖ ≤ c + a := by
    have := norm_le_insert' (wt κ o * Y * wt' κ o) Y
    linarith
  constructor
  · refine (defect_mul κ o _ _).trans ?_
    have := mul_le_mul hd w1 (norm_nonneg _) ha
    have := mul_le_mul hc w2 (norm_nonneg _) hc0
    nlinarith
  · refine (defect_mul κ o _ _).trans ?_
    have := mul_le_mul w2 hY (norm_nonneg _) (by positivity)
    have := mul_le_mul w3 hd (norm_nonneg _) (by norm_num)
    nlinarith

/-- **The transfer inverses are conjugation bounded.** -/
theorem transfer_cb {X : Matrix Λ Λ ℂ} {τ a c : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hX : ‖X‖ ≤ c)
    (hd : ∀ o, ‖wt κ o * X * wt' κ o - X‖ ≤ a) (hd' : ∀ o, ‖wt κ o * Xᵀ * wt' κ o - Xᵀ‖ ≤ a)
    (hsmall : τ * (5 * a + 4 * κ * (c + a)) ≤ 1 / 4) :
    (IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) → ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ 2 →
      CB κ 4 (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹) ∧
    (IsUnit (1 + (τ : ℂ) • ((1 - cplx S) * X)) → ‖(1 + (τ : ℂ) • ((1 - cplx S) * X))⁻¹‖ ≤ 2 →
      CB κ 4 (1 + (τ : ℂ) • ((1 - cplx S) * X))⁻¹) := by
  have hXt : ‖Xᵀ‖ ≤ c := (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hX
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  have hW : (1 - cplx S)ᵀ = 1 - cplx S := by rw [Matrix.transpose_sub, Matrix.transpose_one, cplx_transpose_walk hS]
  have key : ∀ P : Matrix Λ Λ ℂ, (∀ o, ‖wt κ o * P * wt' κ o - P‖ ≤ 5 * a + 4 * κ * (c + a)) →
      ∀ o, ‖wt κ o * (1 + (τ : ℂ) • P) * wt' κ o - (1 + (τ : ℂ) • P)‖ ≤ 1 / (2 * 2) := fun P hP o => by
    rw [defect_one_add, norm_smul, hτn]
    exact (mul_le_mul_of_nonneg_left (hP o) hτ).trans (hsmall.trans (by norm_num))
  constructor
  · intro hu hn
    have h := cb_inv hu (by norm_num) hn (key _ fun o => (defect_walk_mul hS hκ hκ1 hκ2 ha hX o (hd o)).1) ?_
    · exact h.mono (by norm_num)
    · intro o
      have e : (1 + (τ : ℂ) • (X * (1 - cplx S)))ᵀ = 1 + (τ : ℂ) • ((1 - cplx S) * Xᵀ) := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hW]
      rw [e]
      exact key _ (fun o => (defect_walk_mul hS hκ hκ1 hκ2 ha hXt o (hd' o)).2) o
  · intro hu hn
    have h := cb_inv hu (by norm_num) hn (key _ fun o => (defect_walk_mul hS hκ hκ1 hκ2 ha hX o (hd o)).2) ?_
    · exact h.mono (by norm_num)
    · intro o
      have e : (1 + (τ : ℂ) • ((1 - cplx S) * X))ᵀ = 1 + (τ : ℂ) • (Xᵀ * (1 - cplx S)) := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hW]
      rw [e]
      exact key _ (fun o => (defect_walk_mul hS hκ hκ1 hκ2 ha hXt o (hd' o)).1) o

end Walk

/-- `ConjData` passes to the adjoint. -/
lemma ConjData.conjT {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ} (h : ConjData Z κ b₁ b₂) :
    ConjData Zᴴ κ b₁ b₂ := by
  have hu : IsUnit Zᴴ := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h.unit).star)
  have hoff : ‖offPart Zᴴ‖ ≤ b₁ := by rw [offPart_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact h.off
  have hinv : ‖(Zᴴ)⁻¹‖ ≤ b₂ := by rw [← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose]; exact h.inv
  exact ⟨isRangeOne_conjTranspose h.range, hu, h.κ0, h.κ1, h.b₂0, hoff, hinv, h.small⟩

variable {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}

/-- The conjugation defects of `G` and `G*` at an old solution. -/
lemma Old.defect (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) (o : Λ) :
    ‖owt M ((J ^ 9)⁻¹ / 2) o * shiftedResolvent H S (timeOf J) z g * owt' M ((J ^ 9)⁻¹ / 2) o -
        shiftedResolvent H S (timeOf J) z g‖ ≤ 32 * (J ^ 2)⁻¹ ∧
      ‖owt M ((J ^ 9)⁻¹ / 2) o * (shiftedResolvent H S (timeOf J) z g)ᴴ * owt' M ((J ^ 9)⁻¹ / 2) o -
        (shiftedResolvent H S (timeOf J) z g)ᴴ‖ ≤ 32 * (J ^ 2)⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have hc := (h.conjData hS hJ).mono (by positivity) (half_le_self (by positivity))
  have hc' := hc.conjT
  have e : 2 * (2 * J ^ 3) * (4 * ((J ^ 9)⁻¹ / 2) * (2 * J)) * (2 * J ^ 3) = 32 * (J ^ 2)⁻¹ := by
    field_simp
    ring
  constructor
  · have := norm_owt_conj_inv_sub_le hc.range hc.unit hc.κ0 hc.κ1 hc.b₂0 hc.off hc.inv hc.small o
    rw [e] at this
    exact this
  · have := norm_owt_conj_inv_sub_le hc'.range hc'.unit hc'.κ0 hc'.κ1 hc'.b₂0 hc'.off hc'.inv hc'.small o
    rw [e, ← Matrix.conjTranspose_nonsing_inv] at this
    exact this

/-- The conjugation defects of `X = 𝒳(G₁, G₂*)` and of `Xᵀ`. -/
lemma Old.twoRes_defect (hM : 0 < M) (hS : WalkFacts S) (hJ : 4000 ≤ J) {z₁ z₂ : ℂ} {g₁ g₂ : Λ → ℂ}
    (h₁ : Old H S J z₁ g₁) (h₂ : Old H S J z₂ g₂) (o : Λ) :
    ‖wt ((J ^ 9)⁻¹ / 2) o * twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ *
        wt' ((J ^ 9)⁻¹ / 2) o -
        twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ‖ ≤ 64 * J ∧
      ‖wt ((J ^ 9)⁻¹ / 2) o *
          (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ)ᵀ *
          wt' ((J ^ 9)⁻¹ / 2) o -
        (twoRes (shiftedResolvent H S (timeOf J) z₁ g₁) (shiftedResolvent H S (timeOf J) z₂ g₂)ᴴ)ᵀ‖ ≤ 64 * J := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  set G₁ := shiftedResolvent H S (timeOf J) z₁ g₁
  set G₂ := shiftedResolvent H S (timeOf J) z₂ g₂
  have n1 := h₁.norm_res_le hS hJ1
  have n2 := h₂.norm_res_le hS hJ1
  have hz : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, twoRes A (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
    intro A
    ext x y
    simp [twoRes]
  have num : 32 * (J ^ 2)⁻¹ * (2 * J ^ 3) = 64 * J := by field_simp; ring
  have hd0 : (0 : ℝ) ≤ 32 * (J ^ 2)⁻¹ := by positivity
  constructor
  · rw [wt_twoRes_wt', QD.Lib.Approx.twoRes_sub_tel, sub_self, hz, add_zero]
    refine (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← num]
    exact mul_le_mul (h₁.defect hS hJ o).1 n2 (norm_nonneg _) hd0
  · rw [← QD.Lib.twoRes_swap, wt_twoRes_wt', QD.Lib.Approx.twoRes_sub_tel, sub_self, hz, add_zero]
    refine (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans ?_
    rw [← num]
    exact mul_le_mul (h₂.defect hS hJ o).2 n1 (norm_nonneg _) hd0

end QD.Inputchange
