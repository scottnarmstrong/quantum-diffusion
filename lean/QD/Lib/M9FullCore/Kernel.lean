module

public import QD.Lib.Walk
public import QD.Lib.MscLipschitz
public import QD.Lib.MomentKernel
public import QD.Lib.Semicircle

/-!
# Lemma 14.20: the walk kernels at `E` and at `E + iJ^{-10}`

The reference kernels `K = (λ - sS)⁻¹`, `λ = (m₁m₂)⁻¹`, change by
`(λ' - λ) K K'` between two pairs of semicircle values (the resolvent identity); the semicircle values are Lipschitz in the bulk
(`QD.Lib.MscLipschitz`), so between `E` and `E + iJ^{-10}` the kernels change by `O(J^{-10})` times the product of their norms.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.M9FullCore

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma isUnit_walk_and_norm_le {S : Matrix n n ℂ} (hS : ‖S‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) {lam : ℂ} (hl : s < ‖lam‖) :
    IsUnit (lam • (1 : Matrix n n ℂ) - (s : ℂ) • S) ∧ ‖(lam • (1 : Matrix n n ℂ) - (s : ℂ) • S)⁻¹‖ ≤ (‖lam‖ - s)⁻¹ := by
  have hA : ‖(s : ℂ) • S‖ ≤ s := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hS
  exact QD.Lib.Walk.isUnit_and_norm_inv_le hA hl

/-- **The resolvent identity for the walk kernels.** -/
lemma walkKernel_sub_eq (S : Matrix n n ℝ) (s : ℝ) (m₁ m₂ m₁' m₂' : ℂ)
    (hU : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S))
    (hU' : IsUnit (walkLambda m₁' m₂' • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)) :
    walkKernel S s m₁ m₂ - walkKernel S s m₁' m₂' =
      (walkLambda m₁' m₂' - walkLambda m₁ m₂) • (walkKernel S s m₁ m₂ * walkKernel S s m₁' m₂') := by
  set A := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S
  set B := walkLambda m₁' m₂' • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S
  have hA := (Matrix.isUnit_iff_isUnit_det A).1 hU
  have hB := (Matrix.isUnit_iff_isUnit_det B).1 hU'
  have hBA : B - A = (walkLambda m₁' m₂' - walkLambda m₁ m₂) • (1 : Matrix n n ℂ) := by
    simp only [A, B, sub_smul]
    abel
  change A⁻¹ - B⁻¹ = _ • (A⁻¹ * B⁻¹)
  calc A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hA,
          Matrix.mul_one, Matrix.one_mul]
    _ = _ := by rw [hBA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

lemma norm_walkKernel_sub_le (S : Matrix n n ℝ) (s : ℝ) (m₁ m₂ m₁' m₂' : ℂ)
    (hU : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S))
    (hU' : IsUnit (walkLambda m₁' m₂' • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)) :
    ‖walkKernel S s m₁ m₂ - walkKernel S s m₁' m₂'‖ ≤
      ‖walkLambda m₁' m₂' - walkLambda m₁ m₂‖ * (‖walkKernel S s m₁ m₂‖ * ‖walkKernel S s m₁' m₂'‖) := by
  rw [walkKernel_sub_eq S s m₁ m₂ m₁' m₂' hU hU']
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

/-- The change of `λ = (m₁m₂)⁻¹` with the semicircle values, for values of size at least `1/2`. -/
lemma norm_walkLambda_sub_le {m₁ m₂ m₁' m₂' : ℂ} (h₁ : 1 / 2 ≤ ‖m₁‖) (h₂ : 1 / 2 ≤ ‖m₂‖) (h₁' : 1 / 2 ≤ ‖m₁'‖)
    (h₂' : 1 / 2 ≤ ‖m₂'‖) (hb₂ : ‖m₂‖ ≤ 1) (hb₁' : ‖m₁'‖ ≤ 1) :
    ‖walkLambda m₁' m₂' - walkLambda m₁ m₂‖ ≤ 16 * (‖m₁' - m₁‖ + ‖m₂' - m₂‖) := by
  have n₁ : m₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  have n₂ : m₂ ≠ 0 := norm_pos_iff.1 (by linarith)
  have n₁' : m₁' ≠ 0 := norm_pos_iff.1 (by linarith)
  have n₂' : m₂' ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : walkLambda m₁' m₂' - walkLambda m₁ m₂ =
      ((m₁ - m₁') * m₂ + m₁' * (m₂ - m₂')) / (m₁ * m₂ * (m₁' * m₂')) := by
    simp only [walkLambda]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul]
  have hden : 1 / 16 ≤ ‖m₁‖ * ‖m₂‖ * (‖m₁'‖ * ‖m₂'‖) := by
    have := mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)
    have := mul_le_mul h₁' h₂' (by norm_num) (norm_nonneg _)
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have hnum : ‖(m₁ - m₁') * m₂ + m₁' * (m₂ - m₂')‖ ≤ ‖m₁' - m₁‖ + ‖m₂' - m₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_sub_rev m₁, norm_sub_rev m₂]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb₂) (mul_le_of_le_one_left (norm_nonneg _) hb₁')
  nlinarith [norm_nonneg (m₁' - m₁), norm_nonneg (m₂' - m₂)]

lemma norm_mscBoundary_eq_one {E : ℝ} (hE : |E| ≤ 2) : ‖mscBoundary E‖ = 1 := by
  have h4 : 0 ≤ 4 - E ^ 2 := by nlinarith [abs_le.mp hE]
  rw [← Real.sqrt_one, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [mscBoundary, Complex.add_re, Complex.neg_re, Complex.div_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.neg_im, Complex.div_im, Complex.ofReal_im, Complex.mul_im]
  norm_num
  nlinarith [Real.sq_sqrt h4]

/-- The semicircle value at `E + iη` is within `η / (2√((4 - A²)/64))` of the boundary value at `E`. -/
lemma norm_scStieltjes_sub_msc_le {A E η : ℝ} (hE : |E| ≤ A) (hA : A < 2) (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖scStieltjes ⟨E, η⟩ - mscBoundary E‖ ≤ η / (2 * √((4 - A ^ 2) / 64)) := by
  have h := QD.Lib.MscLipschitz.norm_mval_sub_le hE hE hA hη.le hη1 le_rfl zero_le_one
  rw [QD.Lib.Moment.mval_eq, QD.Lib.Moment.mval_eq, ite_eq_left hη, ite_eq_right (lt_irrefl 0)] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show (⟨E, η⟩ : ℂ) - ⟨E, 0⟩ = ⟨0, η⟩ by apply Complex.ext <;> simp, Complex.norm_def, Complex.normSq_apply]
  simp [Real.sqrt_mul_self hη.le]

lemma one_le_norm_walkLambda {m₁ m₂ : ℂ} (h₁ : 0 < ‖m₁‖) (h₂ : 0 < ‖m₂‖) (hb₁ : ‖m₁‖ ≤ 1) (hb₂ : ‖m₂‖ ≤ 1) :
    1 ≤ ‖walkLambda m₁ m₂‖ := by
  rw [walkLambda, norm_inv, norm_mul]
  have : ‖m₁‖ * ‖m₂‖ ≤ 1 := by nlinarith
  exact one_le_inv₀ (mul_pos h₁ h₂) |>.2 this

/-- **The change of the walk kernel** between two pairs of semicircle values of size in `[1/2, 1]`. -/
theorem walkKernel_change {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {m₁ m₂ m₁' m₂' : ℂ} (h₁ : 1 / 2 ≤ ‖m₁‖) (h₂ : 1 / 2 ≤ ‖m₂‖) (h₁' : 1 / 2 ≤ ‖m₁'‖) (h₂' : 1 / 2 ≤ ‖m₂'‖)
    (hb₁ : ‖m₁‖ ≤ 1) (hb₂ : ‖m₂‖ ≤ 1) (hb₁' : ‖m₁'‖ ≤ 1) (hb₂' : ‖m₂'‖ ≤ 1) :
    ‖walkKernel S s m₁ m₂‖ ≤ (1 - s)⁻¹ ∧ ‖walkKernel S s m₁' m₂'‖ ≤ (1 - s)⁻¹ ∧
      ‖walkKernel S s m₁ m₂ - walkKernel S s m₁' m₂'‖ ≤
        16 * (‖m₁' - m₁‖ + ‖m₂' - m₂‖) * (‖walkKernel S s m₁ m₂‖ * ‖walkKernel S s m₁' m₂'‖) := by
  have hl := one_le_norm_walkLambda (by linarith) (by linarith) hb₁ hb₂
  have hl' := one_le_norm_walkLambda (by linarith) (by linarith) hb₁' hb₂'
  obtain ⟨hU, hK⟩ := isUnit_walk_and_norm_le hS hs0 (lt_of_lt_of_le hs1 hl)
  obtain ⟨hU', hK'⟩ := isUnit_walk_and_norm_le hS hs0 (lt_of_lt_of_le hs1 hl')
  have hinv : ∀ l : ℝ, 1 ≤ l → (l - s)⁻¹ ≤ (1 - s)⁻¹ := fun l hl =>
    inv_anti₀ (by linarith) (by linarith)
  refine ⟨hK.trans (hinv _ hl), hK'.trans (hinv _ hl'), ?_⟩
  refine (norm_walkKernel_sub_le S s m₁ m₂ m₁' m₂' hU hU').trans ?_
  exact mul_le_mul_of_nonneg_right (norm_walkLambda_sub_le h₁ h₂ h₁' h₂' hb₂ hb₁')
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end QD.Lib.M9FullCore
