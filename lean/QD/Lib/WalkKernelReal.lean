module

public import QD.Lib.Walk
public import QD.Defs.M1.Shifted

/-!
# Library: the walk kernel `K⁺⁺` at a real bulk energy (proof of Proposition 12.3, proof of Lemma 14.2)

`‖(msc(E+i0)⁻² - tS)⁻¹‖ ≤ 8/(4 - A²)` for `|E| ≤ A < 2`, `0 ≤ t ≤ 1` and a walk matrix `S`, from `|msc(E+i0)| = 1` (the
upper-parameter bound is `QD.Lib.WalkKernelSame.norm_walkKernel_same_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.WalkKernelReal

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `2S - 1` is a symmetric stochastic matrix with nonnegative entries, so `‖S - 1/2‖ ≤ 1/2`. -/
lemma norm_walk_sub_half_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    ‖cplx (walkMatrix c Λ) - (((1 : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)‖ ≤ 1 / 2 := by
  set S := walkMatrix c Λ
  have hT : ‖cplx ((2 : ℝ) • S - 1)‖ ≤ 1 := by
    refine QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ (fun x y => ?_) (fun x y => ?_) (fun x => ?_)
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm, S, QD.Lib.Walk.walkMatrix_symm x y]
    · rcases eq_or_ne x y with rfl | h
      · have := QD.Lib.Walk.half_le_walkMatrix_diag hc hdeg x
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, S]
        linarith
      · have := QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, S]
        linarith
    · rw [Finset.sum_congr rfl fun y _ => Matrix.sub_apply _ _ x y, Finset.sum_sub_distrib]
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, S, QD.Lib.Walk.walkMatrix_row_sum x,
        Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      norm_num
  have e : cplx S - (((1 : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) = ((1 / 2 : ℝ) : ℂ) • cplx ((2 : ℝ) • S - 1) := by
    ext x y
    rcases eq_or_ne x y with rfl | h
    · simp [cplx, Matrix.one_apply_eq]
      ring
    · simp [cplx, Matrix.one_apply_ne h]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The square of the boundary value: `msc(E+i0)² = (E² - 2)/2 - iE√(4-E²)/2`, and its inverse. -/
lemma inv_msc_sq {E : ℝ} (hE : |E| ≤ 2) :
    walkLambda (mscBoundary E) (mscBoundary E) = ⟨(E ^ 2 - 2) / 2, E * √(4 - E ^ 2) / 2⟩ := by
  have hu : √(4 - E ^ 2) ^ 2 = 4 - E ^ 2 := Real.sq_sqrt (by nlinarith [abs_le.mp hE])
  rw [walkLambda]
  refine inv_eq_of_mul_eq_one_right ?_
  apply Complex.ext
  · simp only [mscBoundary, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re]
    linear_combination ((E ^ 2 + 2) / 8) * hu
  · simp only [mscBoundary, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_im]
    linear_combination (-(E * √(4 - E ^ 2)) / 8) * hu

/-- **The bulk bound for `K⁺⁺` at a real energy.** -/
lemma norm_walkKernel_real_le {A E : ℝ} (hE : |E| ≤ A) (hA : A < 2) {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖walkKernel (walkMatrix c Λ) t (mscBoundary E) (mscBoundary E)‖ ≤ 8 / (4 - A ^ 2) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have hE2 : E ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hA2 : A ^ 2 < 4 := by nlinarith
  have hu : √(4 - E ^ 2) ^ 2 = 4 - E ^ 2 := Real.sq_sqrt (by nlinarith)
  set a : ℂ := ⟨(E ^ 2 - 2) / 2 - t / 2, E * √(4 - E ^ 2) / 2⟩ with ha
  set B : Matrix Λ Λ ℂ := (t : ℂ) • (cplx (walkMatrix c Λ) - (((1 : ℝ) / 2 : ℝ) : ℂ) • 1) with hB
  have hBn : ‖B‖ ≤ t / 2 := by
    rw [hB, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have := norm_walk_sub_half_le (Λ := Λ) hc hdeg
    nlinarith
  have hasq : ‖a‖ ^ 2 = t ^ 2 / 4 + (1 - t * (E ^ 2 - 2) / 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ha]
    simp only
    nlinarith [hu]
  have hc0 : (4 - A ^ 2) / 4 ≤ 1 - t * (E ^ 2 - 2) / 2 := by
    rcases le_total (E ^ 2) 2 with h | h
    · nlinarith
    · nlinarith
  have hpos : 0 < (4 - A ^ 2) / 4 := by linarith
  have hlow : t / 2 < ‖a‖ := by
    refine (sq_lt_sq₀ (by linarith) (norm_nonneg _)).1 ?_
    rw [hasq]
    nlinarith
  have hup : ‖a‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [hasq]
    nlinarith
  have hinv := (QD.Lib.Walk.isUnit_and_norm_inv_le hBn hlow).2
  have e : walkKernel (walkMatrix c Λ) t (mscBoundary E) (mscBoundary E) = (a • (1 : Matrix Λ Λ ℂ) - B)⁻¹ := by
    have e1 : walkLambda (mscBoundary E) (mscBoundary E) = a + ((t / 2 : ℝ) : ℂ) := by
      rw [inv_msc_sq (hE.trans hA.le), ha]
      apply Complex.ext <;> simp
    rw [walkKernel, e1, hB]
    congr 1
    push_cast
    module
  rw [e]
  refine hinv.trans ?_
  have hgap : (4 - A ^ 2) / 8 ≤ ‖a‖ - t / 2 := by
    have h1 : (‖a‖ - t / 2) * (‖a‖ + t / 2) = 1 - t * (E ^ 2 - 2) / 2 := by nlinarith [hasq]
    have h2 : 0 < ‖a‖ - t / 2 := by linarith
    nlinarith
  rw [show 8 / (4 - A ^ 2) = ((4 - A ^ 2) / 8)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by linarith) hgap

end QD.Lib.WalkKernelReal
