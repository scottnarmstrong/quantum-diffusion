module

public import QD.Defs.M1.Walk
public import QD.Lib.DirichletForms
public import QD.Lib.RelNormForms
public import QD.Lib.MatrixBasics
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 17.3: matrix facts

A weighted Schur bound, the inverse of a matrix which is block diagonal along a map, ranges of products, the seminorm of a
positive form, and the consequence of the range lemma for a matrix which maps constants to constants
(proof of Lemma 17.3).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open QD.Lib.RelNormForms

namespace QD.M12Averages

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Jensen's bound** for `diag(w) A`, `A` a nonnegative matrix with row sums one: the weighted column sums control the norm. -/
lemma norm_diagonal_mul_le (A : Matrix n n ℂ) (a : n → n → ℝ) (hA : ∀ x y, A x y = (a x y : ℂ)) (ha : ∀ x y, 0 ≤ a x y)
    (hrow : ∀ x, ∑ y, a x y = 1) (w : n → ℂ) {r : ℝ} (hr : 0 ≤ r) (hcol : ∀ y, ∑ x, ‖w x‖ ^ 2 * a x y ≤ r ^ 2) :
    ‖Matrix.diagonal w * A‖ ≤ r := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal w * A)‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun v => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have key : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal w * A) v).ofLp x‖ ^ 2 ≤
      ∑ y, ‖w x‖ ^ 2 * a x y * ‖v.ofLp y‖ ^ 2 := by
    intro x
    have h0 : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal w * A) v).ofLp x = w x * ∑ y, A x y * v.ofLp y := by
      rw [Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rfl
    have h1 : ‖∑ y, A x y * v.ofLp y‖ ≤ ∑ y, a x y * ‖v.ofLp y‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
      rw [norm_mul, hA, Complex.norm_real, Real.norm_of_nonneg (ha x y)]
    have h2 : (∑ y, a x y * ‖v.ofLp y‖) ^ 2 ≤ (∑ y, a x y) * ∑ y, a x y * ‖v.ofLp y‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => ha x y)
        (fun y _ => mul_nonneg (ha x y) (sq_nonneg _)) fun y _ => le_of_eq ?_
      ring
    rw [hrow, one_mul] at h2
    rw [h0, norm_mul, mul_pow]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2) (sq_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)

/-- A matrix which does not couple different fibres of `f` has an inverse with the same property. -/
lemma inv_apply_eq_zero_of_fiber {β : Type*} [DecidableEq β] (f : n → β) {A : Matrix n n ℂ} (hu : IsUnit A)
    (hA : ∀ x y, f x ≠ f y → A x y = 0) {x y : n} (h : f x ≠ f y) : A⁻¹ x y = 0 := by
  set D : Matrix n n ℂ := Matrix.diagonal fun z => if f z = f x then 1 else 0 with hD
  have hc : A * D = D * A := by
    ext i j
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : f i = f j
    · rw [hij, mul_comm]
    · rw [hA i j hij, zero_mul, mul_zero]
  have hd := (Matrix.isUnit_iff_isUnit_det A).1 hu
  have hc' : A⁻¹ * D = D * A⁻¹ := by
    calc A⁻¹ * D = A⁻¹ * D * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hd, Matrix.mul_one]
      _ = A⁻¹ * (D * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * D) * A⁻¹ := by rw [hc]
      _ = D * A⁻¹ := by rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hd, Matrix.one_mul]
  have he := congrFun (congrFun hc' x) y
  rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_eq_right (Ne.symm h), mul_zero, ite_eq_left rfl, one_mul] at he
  exact he.symm

variable {Λ : Finset (Fin 3 → ℤ)}

lemma siteHasRange_mono {r s : ℝ} {A : Matrix Λ Λ ℂ} (h : SiteHasRange r A) (hrs : r ≤ s) : SiteHasRange s A :=
  fun x y hxy => h x y (hrs.trans_lt hxy)

lemma siteHasRange_mul {r s : ℝ} {A B : Matrix Λ Λ ℂ} (hA : SiteHasRange r A) (hB : SiteHasRange s B) :
    SiteHasRange (r + s) (A * B) := by
  intro x y h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : r < supDist x.1 z.1
  · rw [hA x z h1, zero_mul]
  · have h2 : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 z.1 + supDist z.1 y.1 := by
      exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 z.1 y.1
    rw [hB z y (by linarith [not_lt.1 h1]), mul_zero]

lemma siteHasRange_transpose {r : ℝ} {A : Matrix Λ Λ ℂ} (h : SiteHasRange r A) : SiteHasRange r Aᵀ :=
  fun x y hxy => h y x (by rwa [QD.Lib.SupDist.supDist_comm])

lemma siteHasRange_diagonal {r : ℝ} (hr : 0 ≤ r) (d : Λ → ℂ) : SiteHasRange r (Matrix.diagonal d) := by
  intro x y h
  refine Matrix.diagonal_apply_ne d fun hxy => ?_
  rw [hxy, QD.Lib.Walk.supDist_self, Nat.cast_zero] at h
  exact absurd h (not_lt.2 hr)

lemma siteHasRange_sub {r : ℝ} {A B : Matrix Λ Λ ℂ} (hA : SiteHasRange r A) (hB : SiteHasRange r B) :
    SiteHasRange r (A - B) :=
  fun x y h => by rw [Matrix.sub_apply, hA x y h, hB x y h, sub_zero]

lemma siteHasRange_smul {r : ℝ} {A : Matrix Λ Λ ℂ} (hA : SiteHasRange r A) (c : ℂ) : SiteHasRange r (c • A) :=
  fun x y h => by rw [Matrix.smul_apply, hA x y h, smul_zero]

/-- The length in a positive form is the Euclidean length after a square root of the form. -/
lemma exists_formLen_eq_norm {Φ : Matrix n n ℂ} (hΦ : Φ.PosSemidef) :
    ∃ B : Matrix n n ℂ, ∀ u : n → ℂ, formLen Φ u = ‖WithLp.toLp 2 (B *ᵥ u)‖ := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hΦ.nonneg
  refine ⟨B, fun u => ?_⟩
  have h : star u ⬝ᵥ ((star B * B) *ᵥ u) = inner ℂ (WithLp.toLp 2 (B *ᵥ u)) (WithLp.toLp 2 (B *ᵥ u)) := by
    rw [EuclideanSpace.inner_toLp_toLp, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm,
      Matrix.star_eq_conjTranspose, Matrix.star_mulVec]
  have h2 : (inner ℂ (WithLp.toLp 2 (B *ᵥ u)) (WithLp.toLp 2 (B *ᵥ u)) : ℂ).re = ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (WithLp.toLp 2 (B *ᵥ u))).symm
  rw [formLen, h, h2, Real.sqrt_sq (norm_nonneg _)]

lemma formLen_add_smul_le {Φ : Matrix n n ℂ} (hΦ : Φ.PosSemidef) (c : ℂ) (u w : n → ℂ) :
    formLen Φ (c • u + w) ≤ ‖c‖ * formLen Φ u + formLen Φ w := by
  obtain ⟨B, hB⟩ := exists_formLen_eq_norm hΦ
  rw [hB, hB, hB, Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul, ← norm_smul]
  exact norm_add_le _ _

omit [DecidableEq n] in
/-- A bounded form, with bounded factors on both sides (the left factor enters through its transpose). -/
lemma form_sandwich {Φ Y A B : Matrix n n ℂ} {y a b : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hstar : ∀ u : n → ℂ, formLen Φ (star u) = formLen Φ u)
    (hY : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ y * formLen Φ f * formLen Φ w)
    (hA : ∀ u : n → ℂ, formLen Φ (A *ᵥ u) ≤ a * formLen Φ u) (hB : ∀ u : n → ℂ, formLen Φ (B *ᵥ u) ≤ b * formLen Φ u)
    (f w : n → ℂ) : ‖star f ⬝ᵥ ((Aᵀ * Y * B) *ᵥ w)‖ ≤ y * a * b * formLen Φ f * formLen Φ w := by
  have e : star f ⬝ᵥ ((Aᵀ * Y * B) *ᵥ w) = star (star (A *ᵥ star f)) ⬝ᵥ (Y *ᵥ (B *ᵥ w)) := by
    rw [star_star, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h1 : formLen Φ (star (A *ᵥ star f)) ≤ a * formLen Φ f := by
    rw [hstar, ← hstar f]
    exact hA _
  rw [e]
  refine (hY _ _).trans ?_
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hy) (hB w) (formLen_nonneg _ _)
    (mul_nonneg hy (mul_nonneg ha (formLen_nonneg _ _)))
  exact h2.trans_eq (by ring)

/-- **The range lemma for a matrix mapping constants to constants**: `‖W u‖_Φ ≤ (|κ| + C‖W - κ‖)‖u‖_Φ` if `W 𝟙 = κ 𝟙`. -/
lemma formLen_mulVec_le {Φ : Matrix Λ Λ ℂ} (hΦ : Φ.PosSemidef) (hlen : ∀ u : Λ → ℂ, formLen Φ u ≤ √(∑ x, ‖u x‖ ^ 2))
    (hstar : ∀ u : Λ → ℂ, formLen Φ (star u) = formLen Φ u) {C J : ℝ} (hC : 0 ≤ C)
    (hZ : ∀ Z : Matrix Λ Λ ℂ, SiteHasRange J Z → (fun _ => (1 : ℂ)) ᵥ* Z = 0 → ∀ f g : Λ → ℂ,
      ‖star f ⬝ᵥ (Z *ᵥ g)‖ ≤ C * ‖Z‖ * formLen Φ f * √(∑ x, ‖g x‖ ^ 2))
    (hJ : 0 ≤ J) {W : Matrix Λ Λ ℂ} {κ : ℂ} (hW : SiteHasRange J W) (h1 : (W *ᵥ fun _ => 1) = fun _ => κ)
    (u : Λ → ℂ) : formLen Φ (W *ᵥ u) ≤ (‖κ‖ + C * ‖W - κ • (1 : Matrix Λ Λ ℂ)‖) * formLen Φ u := by
  set N : Matrix Λ Λ ℂ := W - κ • (1 : Matrix Λ Λ ℂ) with hN
  have hNr : SiteHasRange J N := by
    refine siteHasRange_sub hW (siteHasRange_smul ?_ κ)
    rw [← Matrix.diagonal_one]
    exact siteHasRange_diagonal hJ _
  have hN1 : (N *ᵥ fun _ => (1 : ℂ)) = 0 := by
    rw [hN, Matrix.sub_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext x
    simp
  have h := hZ Nᵀ (siteHasRange_transpose hNr) (by rw [Matrix.vecMul_transpose, hN1]) (star u) (star (N *ᵥ u))
  set m := N *ᵥ u with hm
  have e : star (star u) ⬝ᵥ (Nᵀ *ᵥ star m) = ((∑ x, ‖m x‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_star, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hm, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hs : ∑ x, ‖(star m) x‖ ^ 2 = ∑ x, ‖m x‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, norm_star]
  have hS0 : 0 ≤ ∑ x, ‖m x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [e, hs, hstar, Complex.norm_real, Real.norm_of_nonneg hS0] at h
  have hm' : √(∑ x, ‖m x‖ ^ 2) ≤ C * ‖N‖ * formLen Φ u := by
    have hk : 0 ≤ C * ‖Nᵀ‖ * formLen Φ u := mul_nonneg (mul_nonneg hC (norm_nonneg _)) (formLen_nonneg _ _)
    have h' : √(∑ x, ‖m x‖ ^ 2) ≤ C * ‖Nᵀ‖ * formLen Φ u := by
      rcases (Real.sqrt_nonneg (∑ x, ‖m x‖ ^ 2)).eq_or_lt with h0 | h0
      · exact h0 ▸ hk
      · refine le_of_mul_le_mul_right ?_ h0
        rwa [Real.mul_self_sqrt hS0]
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (QD.Lib.MatrixBasics.norm_transpose_le_self N) hC) (formLen_nonneg _ _))
  have hWu : W *ᵥ u = κ • u + m := by
    rw [hm, hN, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel]
  rw [hWu, add_mul, mul_comm C ‖N‖]
  refine (formLen_add_smul_le hΦ κ u m).trans (add_le_add le_rfl ((hlen m).trans ?_))
  rwa [mul_comm ‖N‖ C]

end QD.M12Averages
