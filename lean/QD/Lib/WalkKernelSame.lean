module

public import QD.Lib.MomentKernel
public import QD.Lib.Walk

/-!
# Library: the walk kernel `K⁺⁺` of a repeated bulk parameter (proof of Lemma 13.7)

`‖K_t(z, z)‖ = ‖(msc(z)⁻² - tS)⁻¹‖ ≤ 256/(4 - A²)` for `|Re z| ≤ A < 2`, `0 < Im z ≤ 1`, `1/2 ≤ t ≤ 1` and a walk matrix `S`
("on the compact bulk interval `msc(z_j)⁻²` stays a positive distance from `[0, 1]`").
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.WalkKernelSame

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The walk kernel `K⁺⁺` at a bulk parameter has a norm bounded in terms of the energy interval only. -/
lemma norm_walkKernel_same_le {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    ‖walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)‖ ≤ 256 / (4 - A ^ 2) := by
  have hm : QD.Lib.Moment.mval z.re z.im = scStieltjes z := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left him, Complex.eta]
  obtain ⟨-, hpos, hm1, hlam, hc⟩ := QD.Lib.Moment.mval_facts hre hA him.le him1
  rw [hm] at hpos hm1 hlam hc
  set m := scStieltjes z
  set c : ℝ := (4 - A ^ 2) / 64 with hcdef
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hre
  have hc0 : 0 < c := by
    have := mul_lt_mul'' hA hA hA0 hA0
    rw [hcdef, sq]
    linarith
  have hc16 : c ≤ 1 / 16 := by
    have := sq_nonneg A
    rw [hcdef]
    linarith
  set N : ℝ := m.re ^ 2 + m.im ^ 2 with hN
  have hNn : ‖m‖ ^ 2 = N := by
    rw [Complex.sq_norm, Complex.normSq_apply, hN]
    ring
  have hN0 : 0 < N := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hpos 2)
  have hN1 : N ≤ 1 := hNn ▸ pow_le_one₀ (norm_nonneg _) hm1
  set l : ℂ := walkLambda m m with hl
  have hlre : l.re = (m.re ^ 2 - m.im ^ 2) / N ^ 2 := by
    have h : Complex.normSq (m * m) = N ^ 2 := by
      rw [Complex.normSq_mul, ← sq, Complex.normSq_apply, hN]
      ring
    rw [hl, walkLambda, Complex.inv_re, h, Complex.mul_re]
    ring
  have hlsq : Complex.normSq l = (N ^ 2)⁻¹ := by
    rw [hl, walkLambda, Complex.normSq_inv, Complex.normSq_mul, ← sq, Complex.normSq_apply, hN]
    ring
  set a : ℂ := l - ((t / 2 : ℝ) : ℂ) with ha
  have hasq : ‖a‖ ^ 2 = N⁻¹ * (N⁻¹ - t) + 2 * t * m.im ^ 2 * (N⁻¹) ^ 2 + t ^ 2 / 4 := by
    have h : ‖a‖ ^ 2 = Complex.normSq l - t * l.re + t ^ 2 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, ha, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have e : m.re ^ 2 - m.im ^ 2 = N - 2 * m.im ^ 2 := by
      rw [hN]
      ring
    rw [h, hlsq, hlre, e]
    field_simp
    ring
  have hr : 1 ≤ N⁻¹ := one_le_inv_iff₀.2 ⟨hN0, hN1⟩
  have hlow : (t / 2 + c / 4) ^ 2 ≤ ‖a‖ ^ 2 := by
    have h1 : 0 ≤ N⁻¹ * (N⁻¹ - t) := mul_nonneg (by linarith) (by linarith)
    have h2 : c ≤ 2 * t * m.im ^ 2 * (N⁻¹) ^ 2 := by
      have h3 : m.im ^ 2 ≤ 2 * t * m.im ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      exact (hc.trans h3).trans (le_mul_of_one_le_right (le_trans (sq_nonneg _) h3) (one_le_pow₀ hr))
    have h3 : (t / 2 + c / 4) ^ 2 = t ^ 2 / 4 + t * c / 4 + c * c / 16 := by ring
    have h4 : t * c ≤ c := mul_le_of_le_one_left hc0.le ht1
    have h5 : c * c ≤ c := mul_le_of_le_one_left hc0.le (by linarith)
    rw [h3, hasq]
    linarith
  have hna : t / 2 + c / 4 ≤ ‖a‖ := (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 hlow
  set B : Matrix Λ Λ ℂ := (t : ℂ) • (cplx (walkMatrix cf Λ) - (((1 : ℝ) / 2 : ℝ) : ℂ) • 1) with hB
  have hBn : ‖B‖ ≤ t / 2 := by
    have h1 : ‖cplx ((2 : ℝ) • walkMatrix cf Λ - 1)‖ ≤ 1 := by
      refine QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ (fun x y => ?_) (fun x y => ?_) (fun x => ?_)
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, QD.Lib.Walk.walkMatrix_symm x y, eq_comm]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs with h
        · subst h
          have := QD.Lib.Walk.half_le_walkMatrix_diag hcf hdeg x
          linarith
        · have := QD.Lib.Walk.walkMatrix_nonneg hcf hdeg x y
          linarith
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, QD.Lib.Walk.walkMatrix_row_sum x, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        norm_num
    have e : B = ((t / 2 : ℝ) : ℂ) • cplx ((2 : ℝ) • walkMatrix cf Λ - 1) := by
      ext x y
      rcases eq_or_ne x y with rfl | h
      · simp only [hB, cplx, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul]
        push_cast
        ring
      · simp only [hB, cplx, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply_ne h, smul_eq_mul]
        push_cast
        ring
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)]
    exact mul_le_of_le_one_right (by linarith) h1
  have hinv := (QD.Lib.Walk.isUnit_and_norm_inv_le hBn (a := a) (by linarith)).2
  have e : walkKernel (walkMatrix cf Λ) t m m = (a • (1 : Matrix Λ Λ ℂ) - B)⁻¹ := by
    rw [walkKernel, ← hl]
    congr 1
    rw [ha, hB]
    push_cast
    module
  rw [e]
  refine hinv.trans ?_
  have h1 : c / 4 ≤ ‖a‖ - t / 2 := by linarith
  refine (inv_anti₀ (by positivity) h1).trans_eq ?_
  rw [hcdef, inv_div, div_div_eq_mul_div]
  norm_num

end QD.Lib.WalkKernelSame
