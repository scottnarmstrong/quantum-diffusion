module

public import QD.Defs.M2.Ito
public import QD.Lib.Resolvent
public import QD.Lib.ShiftedArg
public import QD.Lib.WardIdentity
public import QD.Lib.SiteTrace
public import QD.Lib.MatrixNorms

/-!
# Library: uniqueness of the trace field among nearby solutions (moved from `QD.Proofs.M6TraceClaim.Unique`)

Two solutions of the shifted equation with `η + τ S Im g ≥ d`, bounded trace fields and a bounded inverse Jacobian differ by a
quantity which is quadratic in their difference; if they are close they are equal.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.NearUnique

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Ward bound for a row of the inverse. -/
lemma sum_row_normSq_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (D : Λ → ℝ) (d : ℝ) (hd : 0 < d) (hD : ∀ x, d ≤ D x)
    (hA : IsUnit A) (hw : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((D x : ℝ) : ℂ))) (p : Λ × Fin M) :
    ∑ q, ‖A⁻¹ p q‖ ^ 2 ≤ d⁻¹ * (A⁻¹ p p).im := by
  have h := congrFun (congrFun (QD.Lib.ward_matrix A D hA hw).2 p) p
  have h1 : matImPart A⁻¹ p p = (((A⁻¹ p p).im : ℝ) : ℂ) := by
    rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.sub_conj, smul_eq_mul]
    push_cast
    field_simp
  have h2 : (A⁻¹ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * A⁻¹ᴴ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p p =
      ((∑ q, D q.1 * ‖A⁻¹ p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [orbDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj', mul_comm]
    push_cast
    rfl
  rw [h1, h2, Complex.ofReal_inj] at h
  rw [h, inv_mul_eq_div, le_div_iff₀ hd, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hD q.1) (sq_nonneg _)

/-- Uniqueness of the trace field among nearby solutions. -/
lemma eq_of_solves (hM : 0 < M) (S : Matrix Λ Λ ℝ) (hSnorm : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH' : H'.IsHermitian) (t : ℝ) (z : ℂ)
    (g g' : Λ → ℂ) (h : SolvesShifted H' S t z g) (h' : SolvesShifted H' S t z g') (d N K Δ : ℝ) (hd : 0 < d)
    (hD : ∀ x, d ≤ z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x)
    (hD' : ∀ x, d ≤ z.im + (1 - t) * (S *ᵥ fun y => (g' y).im) x)
    (hG : ‖shiftedResolvent H' S t z g‖ ≤ N)
    (hJ1 : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H' S t z g) (shiftedResolvent H' S t z g) * cplx S)))
    (hJ : ‖traceSolve S t (shiftedResolvent H' S t z g)‖ ≤ K)
    (hg : ∀ x, ‖g x‖ ≤ 2) (hg' : ∀ x, ‖g' x‖ ≤ 2) (hΔ : ∀ x, ‖g x - g' x‖ ≤ Δ) (hΔ0 : 0 ≤ Δ)
    (hsmall : K * ((1 - t) ^ 2 * N * (2 / d) * Δ) < 1) : g = g' := by
  set G := shiftedResolvent H' S t z g with hGdef
  set G' := shiftedResolvent H' S t z g' with hG'def
  set τ : ℝ := 1 - t with hτ
  set δ : Λ → ℂ := g - g' with hδ
  set w : Λ → ℂ := cplx S *ᵥ δ with hw
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag w with hDdef
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hG
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hJ
  -- the resolvent identity
  have hres : G - G' = G * ((τ : ℂ) • D) * G' := by
    have h1 : shiftedArg H' S t z g' - shiftedArg H' S t z g = (τ : ℂ) • D := by
      have h2 : D = orbDiag (cplx S *ᵥ g) - orbDiag (cplx S *ᵥ g') := by
        rw [hDdef, hw, hδ, Matrix.mulVec_sub]
        exact (Matrix.diagonal_sub _ _).symm
      rw [h2, shiftedArg, shiftedArg, ← hτ]
      module
    rw [← h1]
    exact Matrix.inv_sub_inv ⟨fun _ => h'.1, fun _ => h.1⟩
  have hδeq := QD.Lib.Resolvent.sub_eq_twoRes t z h h'
  rw [← hGdef, ← hG'def, ← hτ, ← hδ, ← Matrix.mulVec_mulVec, ← hw,
    show twoRes G G' *ᵥ w = fun x => siteTrace (G * D * G') x from
      funext fun x => (QD.Lib.siteTrace_mul_orbDiag_mul G G' w x).symm] at hδeq
  -- the remainder
  set r : Λ → ℂ := (1 - (τ : ℂ) • (twoRes G G * cplx S)) *ᵥ δ with hr
  have hrx : ∀ x, r x = -((τ : ℂ) ^ 2 * siteTrace ((G * D) * (G * D * G')) x) := by
    intro x
    have h1 : r x = δ x - (τ : ℂ) * siteTrace (G * D * G) x := by
      rw [hr, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hw, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, QD.Lib.siteTrace_mul_orbDiag_mul]
    have h2 : G * D * G' - G * D * G = -((τ : ℂ) • ((G * D) * (G * D * G'))) := by
      have e : G' - G = -(G * ((τ : ℂ) • D) * G') := by rw [← hres, neg_sub]
      rw [← Matrix.mul_sub, e, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    have h3 : siteTrace (G * D * G') x - siteTrace (G * D * G) x =
        -((τ : ℂ) * siteTrace ((G * D) * (G * D * G')) x) := by
      have h4 := congrArg (fun Z => siteTrace Z x) h2
      have e1 : ∀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTrace (A - B) x = siteTrace A x - siteTrace B x :=
        fun A B => by simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
      have e2 : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, siteTrace (-((τ : ℂ) • A)) x = -((τ : ℂ) * siteTrace A x) :=
        fun A => by
          simp only [siteTrace, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
            ← Finset.mul_sum]
          ring
      simpa only [e1, e2] using h4
    have h5 := congrFun hδeq x
    rw [Pi.smul_apply, smul_eq_mul] at h5
    rw [h1, h5]
    linear_combination (τ : ℂ) * h3
  have hδr : δ = traceSolve S t G *ᵥ r := by
    rw [hr, Matrix.mulVec_mulVec, traceSolve, ← hτ,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hJ1), Matrix.one_mulVec]
  -- rows of the two resolvents
  have hrow : ∀ (f : Λ → ℂ), SolvesShifted H' S t z f → (∀ x, d ≤ z.im + (1 - t) * (S *ᵥ fun y => (f y).im) x) →
      (∀ x, ‖f x‖ ≤ 2) → ∀ x, ∑ a : Fin M, ∑ q, ‖shiftedResolvent H' S t z f (x, a) q‖ ^ 2 ≤ M * (2 / d) := by
    intro f hf hfD hf2 x
    have h1 : ∀ a : Fin M, ∑ q, ‖shiftedResolvent H' S t z f (x, a) q‖ ^ 2 ≤
        d⁻¹ * (shiftedResolvent H' S t z f (x, a) (x, a)).im := fun a =>
      sum_row_normSq_le _ _ d hd hfD hf.1 (QD.Lib.ShiftedArg.arg_sub_conj H' hH' S t z f) (x, a)
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    have h2 : ∑ a : Fin M, shiftedResolvent H' S t z f (x, a) (x, a) = M * f x := by
      rw [hf.2 x, siteTrace, mul_inv_cancel_left₀ hMc]
    have h4 : ((M : ℂ) * f x).im = (M : ℝ) * (f x).im := by simp [Complex.mul_im]
    rw [← Finset.mul_sum, ← Complex.im_sum, h2, h4]
    have h3 : (f x).im ≤ 2 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hf2 x))
    have e : (M : ℝ) * (2 / d) = d⁻¹ * ((M : ℝ) * 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hMr.le) (inv_nonneg.2 hd.le)
  have hwΔ : ∀ x, ‖w x‖ ≤ Δ := by
    intro x
    change ‖∑ y, (S x y : ℂ) * δ y‖ ≤ Δ
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y, ‖(S x y : ℂ) * δ y‖ ≤ S x y * Δ := fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 x y)]
      exact mul_le_mul_of_nonneg_left (hΔ y) (hS0 x y)
    refine (Finset.sum_le_sum fun y _ => h1 y).trans_eq ?_
    rw [← Finset.sum_mul, hS1, one_mul]
  set E : ℝ := ∑ x, ‖δ x‖ ^ 2 with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hwE : ∑ x, ‖w x‖ ^ 2 ≤ E := by
    refine (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (cplx S) δ).trans ?_
    exact mul_le_of_le_one_left hE0 (pow_le_one₀ (norm_nonneg _) hSnorm)
  -- the two factors
  set P : Λ → ℝ := fun x => ∑ a : Fin M, ∑ p, ‖(G * D) (x, a) p‖ ^ 2 with hP
  set Q : Λ → ℝ := fun x => ∑ a : Fin M, ∑ p, ‖(G * D * G') p (x, a)‖ ^ 2 with hQ
  have hPle : ∀ x, P x ≤ Δ ^ 2 * (M * (2 / d)) := by
    intro x
    have h1 : ∀ (a : Fin M) p, ‖(G * D) (x, a) p‖ ^ 2 ≤ Δ ^ 2 * ‖G (x, a) p‖ ^ 2 := fun a p => by
      rw [hDdef, orbDiag, Matrix.mul_diagonal, norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hwΔ _) 2) (sq_nonneg _)
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p _ => h1 a p).trans ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow g h hD hg x) (sq_nonneg _)
  have hQsum : ∑ x, Q x ≤ N ^ 2 * (M * (2 / d) * E) := by
    have h1 : ∑ x, Q x = ∑ q, ∑ p, ‖(G *ᵥ fun p' => (D * G') p' q) p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_assoc]
      rfl
    have h2 : ∀ q, ∑ p, ‖(G *ᵥ fun p' => (D * G') p' q) p‖ ^ 2 ≤ N ^ 2 * ∑ p, ‖(D * G') p q‖ ^ 2 := fun q =>
      (QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le G _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hG 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h3 : ∑ q, ∑ p, ‖(D * G') p q‖ ^ 2 = ∑ y, ‖w y‖ ^ 2 * ∑ a : Fin M, ∑ q, ‖G' (y, a) q‖ ^ 2 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hDdef, orbDiag, Matrix.diagonal_mul, norm_mul, mul_pow]
    rw [h1]
    refine (Finset.sum_le_sum fun q _ => h2 q).trans ?_
    rw [← Finset.mul_sum, h3]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow g' h' hD' hg' y) (sq_nonneg _)).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hwE (mul_nonneg hMr.le (div_nonneg zero_le_two hd.le))
  have hrle : ∀ x, ‖r x‖ ^ 2 ≤ (τ ^ 2 * (M : ℝ)⁻¹) ^ 2 * (P x * Q x) := by
    intro x
    have h1 : ‖∑ a : Fin M, ∑ p, (G * D) (x, a) p * (G * D * G') p (x, a)‖ ≤ √(P x) * √(Q x) := by
      simp only [hP, hQ, ← Fintype.sum_prod_type']
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : ‖r x‖ = τ ^ 2 * (M : ℝ)⁻¹ * ‖∑ a : Fin M, ∑ p, (G * D) (x, a) p * (G * D * G') p (x, a)‖ := by
      rw [hrx, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, siteTrace, norm_mul,
        norm_inv, Complex.norm_natCast, ← mul_assoc]
      rfl
    have hP0 : 0 ≤ P x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hQ0 : 0 ≤ Q x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h2, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt hQ0]
  set κ : ℝ := τ ^ 2 * N * (2 / d) * Δ with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hN0) (div_nonneg zero_le_two hd.le)) hΔ0
  have hrsum : ∑ x, ‖r x‖ ^ 2 ≤ κ ^ 2 * E := by
    have h1 : ∀ x, ‖r x‖ ^ 2 ≤ (τ ^ 2 * (M : ℝ)⁻¹) ^ 2 * (Δ ^ 2 * (M * (2 / d))) * Q x := fun x => by
      refine (hrle x).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPle x) ?_) (sq_nonneg _)
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.mul_sum]
    have hc : 0 ≤ (τ ^ 2 * (M : ℝ)⁻¹) ^ 2 * (Δ ^ 2 * (M * (2 / d))) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hMr.le (div_nonneg zero_le_two hd.le)))
    refine (mul_le_mul_of_nonneg_left hQsum hc).trans_eq ?_
    rw [hκ]
    field_simp
  have hEE : E ≤ (K * κ) ^ 2 * E := by
    have h1 : E ≤ ‖traceSolve S t G‖ ^ 2 * ∑ x, ‖r x‖ ^ 2 := by
      have h2 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (traceSolve S t G) r
      rwa [← hδr] at h2
    refine h1.trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hJ 2) hrsum
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hE1 : E = 0 := by
    have h1 : (K * κ) ^ 2 < 1 := pow_lt_one₀ (mul_nonneg hK0 hκ0) hsmall two_ne_zero
    by_contra hne
    have h2 := mul_lt_mul_of_pos_right h1 (lt_of_le_of_ne hE0 (Ne.symm hne))
    rw [one_mul] at h2
    exact absurd hEE (not_le.2 h2)
  funext x
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hE1 x (Finset.mem_univ _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))

end QD.Lib.NearUnique
