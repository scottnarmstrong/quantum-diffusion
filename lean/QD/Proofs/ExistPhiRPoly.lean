module

public import QD.Statements.Exist.ExistPhiRPoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# `Φ_R` and `Υ_R` are polynomials (`ExistPhiRPoly`, §16.6)

`U_n⁴` is even, so it is `Q(X²)` with `Q = contract 2 (U_n⁴)`. With `sin θ = √(t/12)` the sine formula for `U_n` gives the value of
`phiRPoly` on `(0, 12]`; `U_n(1) = n + 1` gives the value at zero, and `3 U_n'(1) = n (n + 1) (n + 2)` gives that of `upsilonRPoly`.
-/

@[expose] public section

open Polynomial

namespace QD.ExistPhiRPoly

/-- `U_n⁴` is an even polynomial. -/
lemma chebyshevU_pow_four_comp_neg_X (n : ℕ) : (Chebyshev.U ℝ (n : ℤ) ^ 4).comp (-X) = Chebyshev.U ℝ (n : ℤ) ^ 4 := by
  refine Polynomial.funext fun x => ?_
  have h : (((n : ℤ).negOnePow : ℤ) : ℝ) ^ 4 = 1 := by
    rcases Int.units_eq_one_or (n : ℤ).negOnePow with h | h <;> norm_num [h]
  simp only [eval_comp, eval_neg, eval_X, eval_pow, Chebyshev.U_eval_neg, mul_pow, h, one_mul]

/-- An even polynomial is a polynomial in `X²`. -/
lemma expand_two_contract {P : ℝ[X]} (hP : P.comp (-X) = P) : expand ℝ 2 (contract 2 P) = P := by
  ext k
  rw [coeff_expand two_pos]
  split_ifs with h
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel h]
  · have hk : Odd k := Nat.not_even_iff_odd.1 fun he => h he.two_dvd
    have h' := congrArg (fun q : ℝ[X] => q.coeff k) hP
    rw [show (-X : ℝ[X]) = C (-1) * X by simp] at h'
    simp only [comp_C_mul_X_coeff, hk.neg_one_pow] at h'
    linarith

/-- The polynomial `Q` with `Q(x²) = U_n(x)⁴`. -/
noncomputable def evenPart (n : ℕ) : ℝ[X] :=
  contract 2 (Chebyshev.U ℝ (n : ℤ) ^ 4)

lemma expand_evenPart (n : ℕ) : expand ℝ 2 (evenPart n) = Chebyshev.U ℝ (n : ℤ) ^ 4 :=
  expand_two_contract (chebyshevU_pow_four_comp_neg_X n)

lemma evenPart_eval_sq (n : ℕ) (x : ℝ) : (evenPart n).eval (x ^ 2) = (Chebyshev.U ℝ (n : ℤ)).eval x ^ 4 := by
  rw [← expand_eval, expand_evenPart, eval_pow]

lemma natDegree_evenPart_le (n : ℕ) : (evenPart n).natDegree ≤ 2 * n := by
  have h := congrArg natDegree (expand_evenPart n)
  rw [natDegree_expand, natDegree_pow, Chebyshev.natDegree_U_natCast] at h
  omega

lemma derivative_evenPart_eval_one (n : ℕ) :
    (derivative (evenPart n)).eval 1 = 2 * ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 2) * n / 3 := by
  have h := congrArg (fun q : ℝ[X] => (derivative q).eval 1) (expand_evenPart n)
  have hU : 3 * (derivative (Chebyshev.U ℝ (n : ℤ))).eval 1 = ((n : ℝ) + 2) * ((n : ℝ) + 1) * n := by
    exact_mod_cast Chebyshev.derivative_U_eval_one (R := ℝ) (n : ℤ)
  simp only [derivative_expand, derivative_pow, eval_mul, expand_eval, eval_pow, eval_natCast, eval_X, eval_C, one_pow,
    mul_one, Chebyshev.U_eval_one] at h
  push_cast at h
  linear_combination (1 / 2 : ℝ) * h + (2 * ((n : ℝ) + 1) ^ 3 / 3) * hU

lemma phiRPoly_succ (n : ℕ) :
    phiRPoly (n + 1) = C (((n : ℝ) + 1) ^ 4)⁻¹ * (evenPart n).comp (1 - C (1 / 12 : ℝ) * X) := by
  simp [phiRPoly, evenPart]

/-- The value of `phiRPoly` at `t` through any `x` with `x² = 1 - t/12`. -/
lemma phiRPoly_succ_eval (n : ℕ) {t x : ℝ} (hx : x ^ 2 = 1 - t / 12) :
    (phiRPoly (n + 1)).eval t = ((Chebyshev.U ℝ (n : ℤ)).eval x / ((n : ℝ) + 1)) ^ 4 := by
  have ht : 1 - 1 / 12 * t = x ^ 2 := by
    rw [hx]
    ring
  rw [phiRPoly_succ, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, ht, evenPart_eval_sq,
    div_pow, div_eq_inv_mul]

lemma phiRPoly_succ_eval_zero (n : ℕ) : (phiRPoly (n + 1)).eval 0 = 1 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [phiRPoly_succ_eval n (x := 1) (by norm_num), Chebyshev.U_eval_one, Int.cast_natCast, div_self hn, one_pow]

lemma phiRPoly_succ_eval_eq (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) : (phiRPoly (n + 1)).eval t = phiR (n + 1) t := by
  rcases ht0.eq_or_lt with rfl | hpos
  · rw [phiRPoly_succ_eval_zero, phiR, ite_eq_left rfl]
  set s : ℝ := √(t / 12) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs1
  have hcos : Real.cos (Real.arcsin s) ^ 2 = 1 - t / 12 := by
    rw [Real.cos_sq', hsin, hs, Real.sq_sqrt (by positivity)]
  have hU := Chebyshev.U_real_cos (Real.arcsin s) (n : ℤ)
  rw [hsin, Int.cast_natCast] at hU
  rw [phiRPoly_succ_eval n hcos, phiR, ite_eq_right hpos.ne', ← hs, Nat.cast_add_one, ← hU,
    mul_div_mul_right _ _ hs0.ne']

lemma upsilonRPoly_succ_eval_zero (n : ℕ) : (upsilonRPoly (n + 1)).eval 0 = upsilonR (n + 1) 0 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (phiRPoly (n + 1)).coeff 1 = (derivative (phiRPoly (n + 1))).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [upsilonRPoly, ← coeff_zero_eq_eval_zero, coeff_divX, coeff_sub, coeff_one, ite_eq_right (by omega), h1, phiRPoly_succ,
    upsilonR, ite_eq_left rfl]
  simp only [derivative_C_mul, derivative_comp, derivative_sub, derivative_one, derivative_X, mul_one, zero_sub, eval_mul,
    eval_C, eval_neg, eval_comp, eval_sub, eval_one, eval_X, mul_zero, sub_zero, derivative_evenPart_eval_one]
  push_cast
  field_simp
  ring

lemma upsilonRPoly_succ_eval_eq (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 12) :
    (upsilonRPoly (n + 1)).eval t = upsilonR (n + 1) t := by
  rcases ht0.eq_or_lt with rfl | hpos
  · exact upsilonRPoly_succ_eval_zero n
  have h := congrArg (eval t) (divX_mul_X_add (1 - phiRPoly (n + 1)))
  rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, eval_sub, eval_sub, eval_one, eval_one,
    phiRPoly_succ_eval_zero, sub_self, add_zero, phiRPoly_succ_eval_eq n ht0 ht] at h
  rw [upsilonRPoly, upsilonR, ite_eq_right hpos.ne', eq_div_iff hpos.ne', h]

lemma natDegree_phiRPoly_succ_le (n : ℕ) : (phiRPoly (n + 1)).natDegree ≤ 2 * (n + 1) := by
  have hl : (1 - C (1 / 12 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  rw [phiRPoly_succ]
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  exact (Nat.mul_le_mul (natDegree_evenPart_le n) hl).trans (by omega)

theorem proof : QD.ExistPhiRPoly.Stmt := by
  intro R hR
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  exact ⟨fun t ht0 ht => ⟨phiRPoly_succ_eval_eq n ht0 ht, upsilonRPoly_succ_eval_eq n ht0 ht⟩,
    natDegree_phiRPoly_succ_le n, phiRPoly_succ_eval_zero n⟩

end QD.ExistPhiRPoly
