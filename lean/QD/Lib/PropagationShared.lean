module

public import QD.Defs.Model.Semicircle
public import QD.Lib.Semicircle
public import QD.Lib.Walk

/-!
# Library: two facts shared by Proposition 11.5 and Proposition 11.1
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.PropagationShared

/-- `Im m_sc(z) > 0` above the axis: `Im z |m|² = Im m (1 - |m|²)` from the semicircle equation, with `|m| < 1`. -/
lemma im_scStieltjes_pos' {z : ℂ} (hz : 0 < z.im) : 0 < (scStieltjes z).im := by
  obtain ⟨hroot, hm1⟩ := QD.Lib.Semicircle.scStieltjes_equation hz
  set m := scStieltjes z
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hN : m.re * m.re + m.im * m.im < 1 := by
    have h := Complex.sq_norm m
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg m]
  have key : z.im * (m.re * m.re + m.im * m.im) = m.im * (1 - (m.re * m.re + m.im * m.im)) := by
    linear_combination m.re * him - m.im * hre
  have hN0 : 0 < m.re * m.re + m.im * m.im := by
    rcases (add_nonneg (mul_self_nonneg m.re) (mul_self_nonneg m.im)).lt_or_eq with h | h
    · exact h
    · have h1 : m.re = 0 := by nlinarith [mul_self_nonneg m.re, mul_self_nonneg m.im]
      have h2 : m.im = 0 := by nlinarith [mul_self_nonneg m.re, mul_self_nonneg m.im]
      rw [h1, h2] at hre
      linarith
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [mul_pos hz hN0]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A matrix near the identity is invertible. -/
lemma isUnit_of_norm_sub_one_le {T : Matrix σ σ ℂ} {q : ℝ} (h : ‖T - 1‖ ≤ q) (hq : q < 1) : IsUnit T := by
  have h' : ‖1 - T‖ ≤ q := by rwa [norm_sub_rev]
  have := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) h' (by rwa [norm_one])).1
  rwa [one_smul, sub_sub_cancel] at this

end QD.Lib.PropagationShared
