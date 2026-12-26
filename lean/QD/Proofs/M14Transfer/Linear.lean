module

public import QD.Lib.BlockEvent
public import QD.Lib.L1Shells
public import QD.Lib.ImaginaryTools
public import QD.Lib.HermitianResolvent
public import QD.Lib.WardIdentity
public import QD.Defs.M14.Exterior

/-!
# Lemma 19.9: matrix facts

Bounds of matrices on fixed supports, the stability of an inverse and of the least singular value under a small perturbation,
quadratic forms, and the Ward identity as a quadratic form.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M14Transfer

variable {M : ℕ}

/-! ### Bounds on fixed supports -/

/-- A matrix whose site blocks have norm at most `β` maps with norm at most `|S| |T| β`. -/
lemma vecNorm2_le_of_blocks {S T : Type*} [Fintype S] [Fintype T] (W : Matrix (S × Fin M) (T × Fin M) ℂ) {β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ x y, matOpNorm (Matrix.of fun o o' => W (x, o) (y, o')) ≤ β) (u : T × Fin M → ℂ) :
    vecNorm2 (W *ᵥ u) ≤ ((Fintype.card S : ℝ) * Fintype.card T * β) * vecNorm2 u := by
  have h1 := QD.Lib.BlockEvent.sum_norm_sq_le_of_blocks W hβ h u
  refine (sq_le_sq₀ (QD.Lib.L1Shells.vecNorm2_nonneg _)
    (mul_nonneg (by positivity) (QD.Lib.L1Shells.vecNorm2_nonneg _))).1 ?_
  rw [mul_pow, QD.Lib.L1Shells.vecNorm2_sq, QD.Lib.L1Shells.vecNorm2_sq]
  exact h1

/-- A square matrix with entries at most `ε` has norm at most `|n|² ε`. -/
lemma matOpNorm_le_of_entries {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, ‖A i j‖ ≤ ε) : matOpNorm A ≤ (Fintype.card n : ℝ) ^ 2 * ε := by
  refine QD.Lib.L1Shells.matOpNorm_le_of_vecNorm2 A (by positivity) fun u => ?_
  have hu : ∀ j, ‖u j‖ ≤ vecNorm2 u := fun j => by
    rw [QD.Lib.L1Shells.vecNorm2_eq_norm]
    exact PiLp.norm_apply_le (WithLp.toLp 2 u) j
  have h1 : vecNorm2 (A *ᵥ u) ≤ ∑ i, ‖(A *ᵥ u) i‖ := by
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  have h2 : ∀ i, ‖(A *ᵥ u) i‖ ≤ (Fintype.card n : ℝ) * (ε * vecNorm2 u) := fun i => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ε * vecNorm2 u) fun j _ => ?_).trans_eq ?_)
    · rw [norm_mul]
      exact mul_le_mul (h i j) (hu j) (norm_nonneg _) hε
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine h1.trans ((Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Small perturbations -/

lemma isUnit_add_of_small {n : Type*} [Fintype n] [DecidableEq n] (A D : Matrix n n ℂ) (hA : IsUnit A) {K d : ℝ}
    (hK0 : 0 ≤ K) (hK : matOpNorm A⁻¹ ≤ K) (hD : ∀ u, vecNorm2 (D *ᵥ u) ≤ d * vecNorm2 u) (hKd : K * d ≤ 1 / 2) :
    IsUnit (A + D) ∧ matOpNorm (A + D)⁻¹ ≤ 2 * K := by
  have key : ∀ u : n → ℂ, vecNorm2 u ≤ 2 * K * vecNorm2 ((A + D) *ᵥ u) := by
    intro u
    have h1 : vecNorm2 u ≤ K * vecNorm2 (A *ᵥ u) := by
      have e : A⁻¹ *ᵥ (A *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA), Matrix.one_mulVec]
      have h := QD.Lib.L1Shells.vecNorm2_mulVec_le A⁻¹ (A *ᵥ u)
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right hK (QD.Lib.L1Shells.vecNorm2_nonneg _))
    have h2 : vecNorm2 (A *ᵥ u) ≤ vecNorm2 ((A + D) *ᵥ u) + d * vecNorm2 u := by
      have e : A *ᵥ u = (A + D) *ᵥ u - D *ᵥ u := by rw [Matrix.add_mulVec, add_sub_cancel_right]
      rw [e]
      exact (QD.Lib.L1Shells.vecNorm2_sub_le _ _).trans (add_le_add le_rfl (hD u))
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
    have h4 := mul_le_mul_of_nonneg_right hKd (QD.Lib.L1Shells.vecNorm2_nonneg u)
    rw [mul_add, ← mul_assoc K d] at h3
    linarith
  have hU : IsUnit (A + D) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    have h := key (a - b)
    rw [Matrix.mulVec_sub, hab, sub_self] at h
    have h0 : vecNorm2 (0 : n → ℂ) = 0 := by rw [QD.Lib.L1Shells.vecNorm2_eq_norm, WithLp.toLp_zero, norm_zero]
    rw [h0, mul_zero, QD.Lib.L1Shells.vecNorm2_eq_norm] at h
    exact sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 (norm_le_zero_iff.1 h))
  refine ⟨hU, QD.Lib.L1Shells.matOpNorm_le_of_vecNorm2 _ (by positivity) fun v => ?_⟩
  have h := key ((A + D)⁻¹ *ᵥ v)
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.one_mulVec] at h

lemma leastSingularValue_add {m n : Type*} [Fintype m] [Fintype n] [Nonempty n] (B D : Matrix m n ℂ) {a d : ℝ}
    (ha : a ≤ leastSingularValue B) (hD : ∀ u, vecNorm2 (D *ᵥ u) ≤ d * vecNorm2 u) :
    a - d ≤ leastSingularValue (B + D) := by
  classical
  have : Nonempty {u : n → ℂ // vecNorm2 u = 1} := by
    obtain ⟨j⟩ := ‹Nonempty n›
    refine ⟨⟨Pi.single j 1, ?_⟩⟩
    rw [QD.Lib.L1Shells.vecNorm2_eq_norm, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hbdd : BddBelow (Set.range fun u : {u : n → ℂ // vecNorm2 u = 1} => vecNorm2 (B *ᵥ u.1)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact QD.Lib.L1Shells.vecNorm2_nonneg _⟩
  refine le_ciInf fun u => ?_
  have h1 : a ≤ vecNorm2 (B *ᵥ u.1) := ha.trans (ciInf_le hbdd u)
  have h2 : vecNorm2 (B *ᵥ u.1) ≤ vecNorm2 ((B + D) *ᵥ u.1) + d := by
    have e : B *ᵥ u.1 = (B + D) *ᵥ u.1 - D *ᵥ u.1 := by rw [Matrix.add_mulVec, add_sub_cancel_right]
    rw [e]
    refine (QD.Lib.L1Shells.vecNorm2_sub_le _ _).trans (add_le_add le_rfl ((hD u.1).trans_eq ?_))
    rw [u.2, mul_one]
  linarith

/-! ### Quadratic forms -/

/-- The quadratic form `⟨v, Y v⟩` of a matrix. -/
@[expose] noncomputable def qf {n : Type*} [Fintype n] (Y : Matrix n n ℂ) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ (Y *ᵥ v)).re

lemma qf_conj {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m m ℂ) (B : Matrix m n ℂ) (w : n → ℂ) :
    qf (Bᴴ * Y * B) w = qf Y (B *ᵥ w) := by
  unfold qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

lemma star_dot_self {n : Type*} [Fintype n] (w : n → ℂ) : (star w ⬝ᵥ w).re = vecNorm2 w ^ 2 := by
  rw [QD.Lib.L1Shells.vecNorm2_sq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma posSemidef_conj_sub_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Y : Matrix m m ℂ)
    (hY : Y.IsHermitian) (B : Matrix m n ℂ) (c : ℝ) :
    (Bᴴ * Y * B - (c : ℂ) • 1).PosSemidef ↔ ∀ w, c * vecNorm2 w ^ 2 ≤ qf Y (B *ᵥ w) := by
  have hX : (Bᴴ * Y * B - (c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    refine (Matrix.isHermitian_conjTranspose_mul_mul B hY).sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hq : ∀ w : n → ℂ, (star w ⬝ᵥ ((Bᴴ * Y * B - (c : ℂ) • 1) *ᵥ w)).re = qf Y (B *ᵥ w) - c * vecNorm2 w ^ 2 := by
    intro w
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul, star_dot_self, ← qf_conj]
    rfl
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h w
    have h1 := (Complex.le_def.1 (h.2 w)).1
    rw [hq, Complex.zero_re] at h1
    linarith
  · intro h
    refine ⟨hX, fun w => Complex.le_def.2 ⟨?_, ?_⟩⟩
    · rw [hq, Complex.zero_re]
      linarith [h w]
    · rw [Complex.zero_im]
      exact (hX.im_star_dotProduct_mulVec_self w).symm

/-- `⟨v, Y v⟩` moves by at most `‖Y‖ ‖e‖ (2 ‖v‖ + ‖e‖)` when `v` moves by `e`. -/
lemma qf_add_ge {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) {y a e : ℝ} (hy : matOpNorm Y ≤ y)
    (v d : n → ℂ) (ha : vecNorm2 v ≤ a) (he : vecNorm2 d ≤ e) :
    qf Y v - y * e * (2 * a + e) ≤ qf Y (v + d) := by
  have hy0 : 0 ≤ y := (norm_nonneg _).trans hy
  have ha0 : 0 ≤ a := (QD.Lib.L1Shells.vecNorm2_nonneg _).trans ha
  have he0 : 0 ≤ e := (QD.Lib.L1Shells.vecNorm2_nonneg _).trans he
  have b : ∀ (u w : n → ℂ) (p q : ℝ), vecNorm2 u ≤ p → vecNorm2 w ≤ q → ‖star u ⬝ᵥ (Y *ᵥ w)‖ ≤ y * p * q := by
    intro u w p q hu hw
    have h1 : ‖star u ⬝ᵥ (Y *ᵥ w)‖ ≤ vecNorm2 u * vecNorm2 (Y *ᵥ w) := by
      have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 (Y *ᵥ w))
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
      simpa only [QD.Lib.L1Shells.vecNorm2_eq_norm] using h
    have h2 : vecNorm2 (Y *ᵥ w) ≤ y * q :=
      (QD.Lib.L1Shells.vecNorm2_mulVec_le Y w).trans (mul_le_mul hy hw (QD.Lib.L1Shells.vecNorm2_nonneg _) hy0)
    refine h1.trans ((mul_le_mul hu h2 (QD.Lib.L1Shells.vecNorm2_nonneg _)
      ((QD.Lib.L1Shells.vecNorm2_nonneg _).trans hu)).trans_eq ?_)
    ring
  have hr : ∀ (u w : n → ℂ) (p q : ℝ), vecNorm2 u ≤ p → vecNorm2 w ≤ q → -(y * p * q) ≤ (star u ⬝ᵥ (Y *ᵥ w)).re :=
    fun u w p q hu hw => (neg_le_neg ((Complex.abs_re_le_norm _).trans (b u w p q hu hw))).trans (neg_abs_le _)
  have h1 := hr v d a e ha he
  have h2 := hr d v e a he ha
  have h3 := hr d d e e he he
  unfold qf
  rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
    Complex.add_re]
  linear_combination h1 + h2 + h3

/-- The quadratic form of `Im A⁻¹` from the Ward identity. -/
lemma qf_ward {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix (σ × Fin M) (σ × Fin M) ℂ) (d : σ → ℝ) (hA : IsUnit A)
    (hd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) (v : σ × Fin M → ℂ) :
    qf (matImPart A⁻¹) v = ∑ p, d p.1 * ‖(A⁻¹ *ᵥ v) p‖ ^ 2 := by
  rw [(QD.Lib.ward_matrix A d hA hd).1, qf_conj]
  unfold qf orbDiag
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end QD.M14Transfer
