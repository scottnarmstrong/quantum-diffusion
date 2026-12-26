module

public import QD.Lib.Walk
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `M9WalkClaim`: the walk kernel at heights `Im z ≥ 1`

The statement of `M9WalkClaim` allows `h = (τ + η)^{-1/2} ≥ J/A` with `A ≥ 1`, hence heights `η = Im z₁` up to `A²`, while
Lemma 5.5 covers `η ≤ 1`. For `η ≥ 1` the semicircle equation gives `|m|² ≤ 1/2`, so `|λ| ≥ 2 ≥ 2s`, and the Neumann
series bounds the entries of `K_s` by `2^{-|x-y|_∞}`.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M9WalkClaim

/-- At a height `Im z ≥ 1`, a root of `m + m⁻¹ = -z` with `Im m > 0` has `|m|² ≤ 1/2`. -/
lemma normSq_le_half {z m : ℂ} (heq : m + m⁻¹ = -z) (hpos : 0 < m.im) (him : 1 ≤ z.im) :
    Complex.normSq m ≤ 1 / 2 := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hpos
  have hN : 0 < Complex.normSq m := Complex.normSq_pos.2 hm
  have hb : m.im = Complex.normSq m * (z.im + m.im) := by
    have h := congrArg Complex.im heq
    rw [Complex.add_im, Complex.inv_im, Complex.neg_im] at h
    field_simp at h
    linarith
  have hsq : m.im ^ 2 ≤ Complex.normSq m := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg m.re]
  set N := Complex.normSq m
  set b := m.im
  have hbN : N ≤ b := by nlinarith
  have h1 : N * (z.im + b) ^ 2 ≤ 1 := by
    have : N ^ 2 * (z.im + b) ^ 2 ≤ N := by
      calc N ^ 2 * (z.im + b) ^ 2 = (N * (z.im + b)) ^ 2 := by ring
        _ = b ^ 2 := by rw [← hb]
        _ ≤ N := hsq
    nlinarith
  have h2 : N * (1 + N) ^ 2 ≤ 1 := by
    have : (1 + N) ^ 2 ≤ (z.im + b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  nlinarith

/-- Two such roots have a product of norm at most `1/2`. -/
lemma norm_mul_le_half {m₁ m₂ : ℂ} (h₁ : Complex.normSq m₁ ≤ 1 / 2) (h₂ : Complex.normSq m₂ ≤ 1 / 2) :
    ‖m₁ * m₂‖ ≤ 1 / 2 := by
  have h : ‖m₁ * m₂‖ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mul]
    have := Complex.normSq_nonneg m₁
    have := Complex.normSq_nonneg m₂
    nlinarith
  nlinarith [norm_nonneg (m₁ * m₂)]

variable {Λ : Finset (Fin 3 → ℤ)} {cf : Cond}

/-- The Neumann bound: for `‖λ‖ ≥ 2` and `0 ≤ s ≤ 1`, the entries of `(λ - sS)⁻¹` are at most `2^{-|x-y|_∞}`. -/
lemma norm_inv_apply_le (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {lam : ℂ} (hlam : 2 ≤ ‖lam‖)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (x y : Λ) :
    ‖(lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix cf Λ))⁻¹ x y‖ ≤ (1 / 2) ^ supDist x.1 y.1 := by
  obtain ⟨-, -, -, hS, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf hdeg
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlam
    norm_num at hlam
  set B : Matrix Λ Λ ℂ := (lam⁻¹ * s) • cplx (walkMatrix cf Λ) with hBdef
  have hB : ‖B‖ ≤ 1 / 2 := by
    rw [hBdef, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0]
    have h2 : ‖lam‖⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc ‖lam‖⁻¹ * s * ‖cplx (walkMatrix cf Λ)‖ ≤ 1 / 2 * 1 * 1 := by
          gcongr
      _ = 1 / 2 := by norm_num
  have hrange : ∀ u v : Λ, B u v ≠ 0 → supDist u.1 v.1 ≤ 1 := by
    intro u v huv
    refine QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero (cf := cf) u v fun h => huv ?_
    simp [hBdef, cplx, h]
  have hdec := QD.Lib.Walk.norm_inv_one_sub_apply_le hB (by norm_num) (fun u v : Λ => supDist u.1 v.1)
    (fun u => QD.Lib.Walk.supDist_self u.1) (fun u v w => QD.Lib.Walk.supDist_triangle u.1 v.1 w.1) hrange x y
  have hunit := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hB (by rw [norm_one]; norm_num)).1
  rw [one_smul] at hunit
  have hfac : lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix cf Λ) = lam • (1 - B) := by
    rw [smul_sub, hBdef, smul_smul, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
  have hinv : (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix cf Λ))⁻¹ = lam⁻¹ • (1 - B)⁻¹ := by
    rw [hfac]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam0, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)]
  have happ := congrArg (fun M : Matrix Λ Λ ℂ => ‖M x y‖) hinv
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv] at happ
  rw [happ]
  have hl : ‖lam‖⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ supDist x.1 y.1 := by positivity
  calc ‖lam‖⁻¹ * ‖(1 - B)⁻¹ x y‖ ≤ 1 / 2 * ((1 / 2) ^ supDist x.1 y.1 * (1 - 1 / 2)⁻¹) :=
        mul_le_mul hl hdec (norm_nonneg _) (by norm_num)
    _ = (1 / 2) ^ supDist x.1 y.1 := by ring

/-- `2^{-d} ≤ 4 (1 + d)⁻¹ exp(-c d/J)` for `0 < c ≤ 1/4` and `J ≥ 1`. -/
lemma half_pow_le (d : ℕ) {c J : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hJ : 1 ≤ J) :
    (1 / 2 : ℝ) ^ d ≤ 4 * (1 + (d : ℝ))⁻¹ * Real.exp (-c * d / J) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : 1 + (d : ℝ) ≤ 4 * Real.exp (d / 4) := by
    have := Real.add_one_le_exp (d / 4 : ℝ)
    linarith
  have hpow : (1 / 2 : ℝ) ^ d = Real.exp (-(d * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  have hlog : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 : Real.exp (-(d * Real.log 2)) * Real.exp (d / 4) ≤ Real.exp (-c * d / J) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : c * d / J ≤ d / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : -c * d / J = -(c * d / J) := by ring
    nlinarith
  have hpos : 0 < 1 + (d : ℝ) := by linarith
  rw [hpow, mul_comm 4, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hpos]
  calc Real.exp (-(d * Real.log 2)) * (1 + d) ≤ Real.exp (-(d * Real.log 2)) * (4 * Real.exp (d / 4)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 4 * (Real.exp (-(d * Real.log 2)) * Real.exp (d / 4)) := by ring
    _ ≤ 4 * Real.exp (-c * d / J) := by gcongr

end QD.M9WalkClaim
