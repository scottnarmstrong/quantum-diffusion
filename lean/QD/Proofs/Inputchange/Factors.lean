module

public import QD.Proofs.Inputchange.Local
public import QD.Lib.Schur
public import QD.Lib.LocalitySetup

/-!
# Proposition 12.3: the undifferentiated factors under exponential conjugation (proof of Proposition 12.3)

"The transform and the left factor in (11.2) have bounded norms on the segment ... replacing the factors by the band
approximations of Step 1." In place of band approximations, a factor `Y` is *conjugation bounded* at slope `κ` with constant
`L` (`CB κ L Y`) when `‖D_o Y D_o⁻¹‖ ≤ L` and `‖D_o⁻¹ Y D_o‖ ≤ L` for every root `o`. A localized matrix stays localized under
multiplication by such factors (`SLoc.mul_left`, `SLoc.mul_right` of `Local.lean`). This file gives the calculus of `CB`
(sums, products, scalars, transposes) and the basic cases:
* Schur's test with the weight `e^{κ|x-y|_∞}` (`cb_of_rows`), so the walk `S` (`cb_walk`), the grid average `𝒬`
  (`cb_cellAverage`) and diagonal matrices (`cb_diagonal`);
* pointwise localized site functions give localized diagonals (`sLoc_diagonal`), and a stochastic matrix of finite range
  keeps them localized (`mulVec_loc`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The inverse weight is diagonal. -/
lemma wt'_eq (κ : ℝ) (o : Λ) :
    wt' κ o = Matrix.diagonal fun x => ((Real.exp (-(κ * supDist x.1 o.1)) : ℝ) : ℂ) := by
  have h1 : (wt κ o)⁻¹ = wt' κ o := Matrix.inv_eq_right_inv (wt_mul_wt' κ o)
  have h2 : (wt κ o)⁻¹ = Matrix.diagonal fun x => ((Real.exp (-(κ * supDist x.1 o.1)) : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [wt_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [← h1, h2]

lemma conj'_apply (κ : ℝ) (o : Λ) (B : Matrix Λ Λ ℂ) (x y : Λ) :
    (wt' κ o * B * wt κ o) x y = ((Real.exp (κ * supDist y.1 o.1 - κ * supDist x.1 o.1) : ℝ) : ℂ) * B x y := by
  rw [wt'_eq, wt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (B x y), mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, mul_comm]
  ring_nf

/-- Conjugation bounded at slope `κ` with constant `L`, in both directions, at every root. -/
def CB (κ L : ℝ) (Y : Matrix Λ Λ ℂ) : Prop :=
  ∀ o, ‖wt κ o * Y * wt' κ o‖ ≤ L ∧ ‖wt' κ o * Y * wt κ o‖ ≤ L

variable {κ L L' : ℝ} {Y Z : Matrix Λ Λ ℂ}

lemma CB.left (h : CB κ L Y) (o : Λ) : ‖wt κ o * Y * wt' κ o‖ ≤ L := (h o).1

lemma CB.right (h : CB κ L Y) (o : Λ) : ‖wt' κ o * Y * wt κ o‖ ≤ L := (h o).2

lemma CB.of (h : ∀ o : Λ, ‖wt κ o * Y * wt' κ o‖ ≤ L ∧ ‖wt' κ o * Y * wt κ o‖ ≤ L) : CB κ L Y := h

lemma CB.mono (h : CB κ L Y) (hL : L ≤ L') : CB κ L' Y := fun o => ⟨(h o).1.trans hL, (h o).2.trans hL⟩

lemma cb_one (κ : ℝ) : CB κ 1 (1 : Matrix Λ Λ ℂ) := fun o => by
  rw [Matrix.mul_one, wt_mul_wt', Matrix.mul_one, wt'_mul_wt]
  exact ⟨QD.Lib.Approx.norm_one_le, QD.Lib.Approx.norm_one_le⟩

lemma CB.add (h : CB κ L Y) (h' : CB κ L' Z) : CB κ (L + L') (Y + Z) := fun o => by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add (h o).1 (h' o).1), (norm_add_le _ _).trans (add_le_add (h o).2 (h' o).2)⟩

lemma CB.sub (h : CB κ L Y) (h' : CB κ L' Z) : CB κ (L + L') (Y - Z) := fun o => by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact ⟨(norm_sub_le _ _).trans (add_le_add (h o).1 (h' o).1), (norm_sub_le _ _).trans (add_le_add (h o).2 (h' o).2)⟩

lemma CB.smul (h : CB κ L Y) (c : ℂ) : CB κ (‖c‖ * L) (c • Y) := fun o => by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_smul]
  exact ⟨mul_le_mul_of_nonneg_left (h o).1 (norm_nonneg _), mul_le_mul_of_nonneg_left (h o).2 (norm_nonneg _)⟩

lemma CB.mul (h : CB κ L Y) (h' : CB κ L' Z) : CB κ (L * L') (Y * Z) := fun o => by
  have e1 : wt κ o * (Y * Z) * wt' κ o = (wt κ o * Y * wt' κ o) * (wt κ o * Z * wt' κ o) := by
    rw [show wt κ o * Y * wt' κ o * (wt κ o * Z * wt' κ o) = wt κ o * Y * (wt' κ o * wt κ o) * Z * wt' κ o by
      simp only [Matrix.mul_assoc], wt'_mul_wt, Matrix.mul_one, Matrix.mul_assoc (wt κ o) Y Z]
  have e2 : wt' κ o * (Y * Z) * wt κ o = (wt' κ o * Y * wt κ o) * (wt' κ o * Z * wt κ o) := by
    rw [show wt' κ o * Y * wt κ o * (wt' κ o * Z * wt κ o) = wt' κ o * Y * (wt κ o * wt' κ o) * Z * wt κ o by
      simp only [Matrix.mul_assoc], wt_mul_wt', Matrix.mul_one, Matrix.mul_assoc (wt' κ o) Y Z]
  rw [e1, e2]
  have hL : 0 ≤ L := (norm_nonneg _).trans (h o).1
  exact ⟨(norm_mul_le _ _).trans (mul_le_mul (h o).1 (h' o).1 (norm_nonneg _) hL),
    (norm_mul_le _ _).trans (mul_le_mul (h o).2 (h' o).2 (norm_nonneg _) hL)⟩

lemma CB.transpose (h : CB κ L Y) : CB κ L Yᵀ := fun o => by
  have e1 : (wt' κ o * Y * wt κ o)ᵀ = wt κ o * Yᵀ * wt' κ o := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, wt_eq, wt'_eq, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have e2 : (wt κ o * Y * wt' κ o)ᵀ = wt' κ o * Yᵀ * wt κ o := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, wt_eq, wt'_eq, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  rw [← e1, ← e2]
  exact ⟨(QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (h o).2,
    (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (h o).1⟩

/-- The weight ratio is at most `e^{κ|x-y|}`. -/
lemma exp_ratio_le {κ : ℝ} (hκ : 0 ≤ κ) (o x y : Λ) :
    Real.exp (κ * supDist x.1 o.1 - κ * supDist y.1 o.1) ≤ Real.exp (κ * supDist x.1 y.1) := by
  refine Real.exp_le_exp.2 ?_
  have h : (supDist x.1 o.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 o.1 := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
  have := mul_le_mul_of_nonneg_left h hκ
  rw [mul_add] at this
  linarith

/-- **Schur's test with exponential weights.** -/
lemma cb_of_rows {κ B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (hrow : ∀ x, ∑ y, ‖Y x y‖ * Real.exp (κ * supDist x.1 y.1) ≤ B)
    (hcol : ∀ y, ∑ x, ‖Y x y‖ * Real.exp (κ * supDist x.1 y.1) ≤ B) : CB κ B Y := fun o => by
  have he : ∀ x y, ‖(wt κ o * Y * wt' κ o) x y‖ ≤ ‖Y x y‖ * Real.exp (κ * supDist x.1 y.1) := fun x y => by
    rw [conj_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_ratio_le hκ o x y) (norm_nonneg _)
  have he' : ∀ x y, ‖(wt' κ o * Y * wt κ o) x y‖ ≤ ‖Y x y‖ * Real.exp (κ * supDist x.1 y.1) := fun x y => by
    rw [conj'_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_left ((exp_ratio_le hκ o y x).trans_eq ?_) (norm_nonneg _)
    rw [QD.Lib.SupDist.supDist_comm]
  exact ⟨QD.Lib.Schur.norm_le_of_row_col_sum _ hB
      (fun x => (Finset.sum_le_sum fun y _ => he x y).trans (hrow x))
      (fun y => (Finset.sum_le_sum fun x _ => he x y).trans (hcol y)),
    QD.Lib.Schur.norm_le_of_row_col_sum _ hB
      (fun x => (Finset.sum_le_sum fun y _ => he' x y).trans (hrow x))
      (fun y => (Finset.sum_le_sum fun x _ => he' x y).trans (hcol y))⟩

/-- A nonnegative matrix with row and column sums at most one and range `R`. -/
lemma cb_stochastic {A : Matrix Λ Λ ℝ} {R κ : ℝ} (hκ : 0 ≤ κ) (h0 : ∀ x y, 0 ≤ A x y) (hrow : ∀ x, ∑ y, A x y ≤ 1)
    (hcol : ∀ y, ∑ x, A x y ≤ 1) (hR : ∀ x y, A x y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ R) :
    CB κ (Real.exp (κ * R)) (cplx A) := by
  have he : ∀ x y, ‖cplx A x y‖ * Real.exp (κ * supDist x.1 y.1) ≤ A x y * Real.exp (κ * R) := fun x y => by
    rw [cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (h0 x y)]
    by_cases hA : A x y = 0
    · rw [hA, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hR x y hA) hκ)) (h0 x y)
  refine cb_of_rows hκ (Real.exp_pos _).le (fun x => ?_) (fun y => ?_)
  · refine (Finset.sum_le_sum fun y _ => he x y).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hrow x)
  · refine (Finset.sum_le_sum fun x _ => he x y).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hcol y)

/-- The grid average is conjugation bounded with constant `e^{κ b_𝒬}`. -/
lemma cb_cellAverage (𝒢 : Finpartition Λ) {κ : ℝ} (hκ : 0 ≤ κ) :
    CB κ (Real.exp (κ * M3.gridDiameter 𝒢)) (cellAverage 𝒢) := by
  rw [QD.Lib.cellAverage_eq_cplx]
  have hsym : ∀ x y, QD.Lib.realAverage 𝒢 x y = QD.Lib.realAverage 𝒢 y x := fun x y => by
    have h := congrFun (congrFun (QD.Lib.cellAverage_transpose (𝒢 := 𝒢)) x) y
    rw [QD.Lib.cellAverage_eq_cplx, Matrix.transpose_apply, cplx, Matrix.map_apply, Matrix.map_apply] at h
    exact_mod_cast h.symm
  refine cb_stochastic hκ (QD.Lib.realAverage_nonneg 𝒢) (fun x => (QD.Lib.realAverage_row_sum 𝒢 x).le)
    (fun y => ?_) fun x y hxy => ?_
  · rw [show ∑ x, QD.Lib.realAverage 𝒢 x y = ∑ x, QD.Lib.realAverage 𝒢 y x from
      Finset.sum_congr rfl fun x _ => hsym x y]
    exact (QD.Lib.realAverage_row_sum 𝒢 y).le
  · refine QD.Lib.Locality.rng_cellAverage 𝒢 x y ?_
    rw [QD.Lib.cellAverage_eq_cplx, cplx, Matrix.map_apply]
    exact_mod_cast hxy

/-- A diagonal matrix is conjugation bounded by the maximum of its entries. -/
lemma cb_diagonal {f : Λ → ℂ} {B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    CB κ B (Matrix.diagonal f) := by
  have he : ∀ x y, ‖Matrix.diagonal f x y‖ * Real.exp (κ * supDist x.1 y.1) = if x = y then ‖f x‖ else 0 :=
    fun x y => by
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.diagonal_apply_eq, QD.Lib.Walk.supDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
          ite_eq_left rfl]
      · rw [Matrix.diagonal_apply_ne _ hxy, norm_zero, zero_mul, ite_eq_right hxy]
  refine cb_of_rows hκ hB (fun x => ?_) (fun y => ?_)
  · rw [Finset.sum_congr rfl fun y _ => he x y, Finset.sum_ite_eq]
    simpa using hf x
  · rw [Finset.sum_congr rfl fun x _ => he x y, Finset.sum_ite_eq']
    simpa using hf y

/-- **A pointwise localized site function gives a localized diagonal.** -/
lemma sLoc_diagonal {f : Λ → ℂ} {K : ℝ} (hK : 0 ≤ K) (o : Λ)
    (hf : ∀ x, ‖f x‖ ≤ K * Real.exp (-(2 * κ * supDist x.1 o.1))) : SLoc κ o K (Matrix.diagonal f) := by
  rw [sLoc_iff, wt_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have h := (cb_diagonal (κ := 0) le_rfl hK (f := fun x => ((Real.exp (κ * supDist x.1 o.1) : ℝ) : ℂ) * f x *
    ((Real.exp (κ * supDist x.1 o.1) : ℝ) : ℂ)) fun x => ?_) o
  · rw [wt_eq, wt'_eq] at h
    simp only [zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.one_mul,
      Matrix.mul_one] at h
    exact h.1
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (κ * supDist x.1 o.1) * ‖f x‖ * Real.exp (κ * supDist x.1 o.1) =
          Real.exp (2 * κ * supDist x.1 o.1) * ‖f x‖ := by rw [mul_comm _ (Real.exp _), ← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * κ * supDist x.1 o.1) * (K * Real.exp (-(2 * κ * supDist x.1 o.1))) :=
          mul_le_mul_of_nonneg_left (hf x) (Real.exp_pos _).le
      _ = K := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **A matrix of range `R` with absolute row sums at most one keeps a site function localized.** -/
lemma mulVec_loc {W : Matrix Λ Λ ℂ} {R K : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hW : ∀ x, ∑ y, ‖W x y‖ ≤ 1)
    (hR : ∀ x y, W x y ≠ 0 → (supDist x.1 y.1 : ℝ) ≤ R) {f : Λ → ℂ} (o : Λ)
    (hf : ∀ y, ‖f y‖ ≤ K * Real.exp (-(2 * κ * supDist y.1 o.1))) (x : Λ) :
    ‖(W *ᵥ f) x‖ ≤ K * Real.exp (2 * κ * R) * Real.exp (-(2 * κ * supDist x.1 o.1)) := by
  have hterm : ∀ y, ‖W x y * f y‖ ≤ ‖W x y‖ * (K * Real.exp (2 * κ * R) * Real.exp (-(2 * κ * supDist x.1 o.1))) := by
    intro y
    rw [norm_mul]
    by_cases h0 : W x y = 0
    · rw [h0, norm_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ((hf y).trans ?_) (norm_nonneg _)
    have htri : (supDist x.1 o.1 : ℝ) ≤ supDist x.1 y.1 + supDist y.1 o.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle _ _ _
    have h1 := hR x y h0
    rw [mul_assoc K (Real.exp _) (Real.exp _), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have h2 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * κ)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * κ)
    rw [mul_add] at h2
    linarith
  calc ‖(W *ᵥ f) x‖ ≤ ∑ y, ‖W x y‖ * (K * Real.exp (2 * κ * R) * Real.exp (-(2 * κ * supDist x.1 o.1))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hterm y)
    _ = (∑ y, ‖W x y‖) * (K * Real.exp (2 * κ * R) * Real.exp (-(2 * κ * supDist x.1 o.1))) := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (hW x)

end QD.Inputchange
