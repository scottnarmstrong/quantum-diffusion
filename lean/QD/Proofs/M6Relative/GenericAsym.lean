module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 10.7, Step 3 (generic): the band errors are below every prescribed power (proof of Lemma 10.7)

"Beyond `M^{3b+5}` both absolute block sums are smaller than every prescribed power of `(n+M)^{-1}`"; "shell summation …
gives `sup_x ∑_{|x-y|_∞ > h₀M^{0.001}} ‖G_{xy}‖ ≤ C_q h₀^{5/2} M^{-0.001(q-5)/2}`" with "`q > 5 + 2000(N + 5b/2)`".

Pure arithmetic, at a real `x = M ≥ 1`:
* `near_small`: for `q ≥ 2000(q_L + 4b + 2)` and `x ≥ 54√C_pos (2 + 2C_pr q)^{q/2}`, at lengths `0 < h ≤ 2h₀`,
  `1/2 ≤ h₀ ≤ x^b`: `√(x C_pos)·54(1 + C_pr q h)^{q/2}(1 + h₀x^{0.001})^{(7-q)/2} ≤ x^{-q_L}` (the error of `band_near` at the
  width `w = h₀x^{0.001}`).
* `far_small`: for `log(n + 1) ≤ x` and `2(q_L + 3 + b) + log(2C') ≤ κx`:
  `(n + 1)³·2C'x^{2b}e^{-κx²} ≤ (n + x)^{-q_L}` (the error of `band_far` at the width `x^{2b+2}` with `‖G‖ ≤ C'x^{2b}`,
  `κ = c/(1 + 2C_H C')`, see `far_ratio`).
-/

@[expose] public section

namespace QD.M6Relative

/-- **The band error at `W = M`** is below `M^{-q_L}` once the order `q` is large. -/
lemma near_small {qL b Cpr Cpos q x h h₀ : ℝ} (hb : 0 < b) (hCpr : 0 < Cpr)
    (hq : 2000 * (qL + 4 * b + 2) ≤ q) (hq7 : 7 ≤ q) (hx1 : 1 ≤ x)
    (hx : 54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2) ≤ x) (hh : 0 < h) (hhh : h ≤ 2 * h₀) (hh₀ : 1 / 2 ≤ h₀)
    (hh₀b : h₀ ≤ x ^ b) :
    √(x * Cpos) * (54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2)) ≤ x ^ (-qL) := by
  have hx0 : 0 < x := by linarith
  have hh₀0 : 0 < h₀ := by linarith
  have hq0 : 0 ≤ q := by linarith
  have ha0 : 0 < 2 + 2 * Cpr * q := by have := mul_nonneg (mul_nonneg zero_le_two hCpr.le) hq0; linarith
  have hCq : 0 ≤ Cpr * q := mul_nonneg hCpr.le hq0
  have h1 : (1 + Cpr * q * h) ^ (q / 2) ≤ ((2 + 2 * Cpr * q) * h₀) ^ (q / 2) := by
    refine Real.rpow_le_rpow (by have := mul_nonneg hCq hh.le; linarith) ?_ (by linarith)
    have : Cpr * q * h ≤ Cpr * q * (2 * h₀) := mul_le_mul_of_nonneg_left hhh hCq
    nlinarith
  have hxa : 0 < x ^ (0.001 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hw0 : 0 < h₀ * x ^ (0.001 : ℝ) := mul_pos hh₀0 hxa
  have h2 : (1 + h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2) ≤ (h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2) :=
    Real.rpow_le_rpow_of_nonpos hw0 (by linarith) (by linarith)
  have e : ((2 + 2 * Cpr * q) * h₀) ^ (q / 2) * (h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2) =
      (2 + 2 * Cpr * q) ^ (q / 2) * (h₀ ^ (7 / 2 : ℝ) * x ^ ((0.001 : ℝ) * ((7 - q) / 2))) := by
    rw [Real.mul_rpow ha0.le hh₀0.le, Real.mul_rpow hh₀0.le hxa.le, ← Real.rpow_mul hx0.le]
    have : h₀ ^ (q / 2) * h₀ ^ ((7 - q) / 2) = h₀ ^ (7 / 2 : ℝ) := by
      rw [← Real.rpow_add hh₀0]
      congr 1
      ring
    rw [← this]
    ring
  have h3 : h₀ ^ (7 / 2 : ℝ) ≤ x ^ (b * (7 / 2)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hh₀0.le hh₀b (by norm_num)
  have hsq : √(x * Cpos) = √Cpos * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hx0.le, Real.sqrt_eq_rpow, mul_comm]
  have hexp : x * (x ^ (1 / 2 : ℝ) * (x ^ (b * (7 / 2)) * x ^ ((0.001 : ℝ) * ((7 - q) / 2)))) ≤ x ^ (-qL) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have e2 : ∀ y : ℝ, x * x ^ y = x ^ (1 + y) := fun y => by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [e2]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hP : 0 ≤ (1 + Cpr * q * h) ^ (q / 2) := Real.rpow_nonneg (by have := mul_nonneg hCq hh.le; linarith) _
  have hQ : 0 ≤ (1 + h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2) := Real.rpow_nonneg (by linarith) _
  have hA : 0 ≤ (2 + 2 * Cpr * q) ^ (q / 2) := Real.rpow_nonneg ha0.le _
  have hX2 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hX3 : 0 ≤ x ^ ((0.001 : ℝ) * ((7 - q) / 2)) := Real.rpow_nonneg hx0.le _
  calc √(x * Cpos) * (54 * (1 + Cpr * q * h) ^ (q / 2) * (1 + h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2))
      ≤ √(x * Cpos) * (54 * ((2 + 2 * Cpr * q) * h₀) ^ (q / 2) * (h₀ * x ^ (0.001 : ℝ)) ^ ((7 - q) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 hQ
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_pos ha0 hh₀0).le _))) (Real.sqrt_nonneg _)
    _ = (54 * √Cpos * (2 + 2 * Cpr * q) ^ (q / 2)) *
          (x ^ (1 / 2 : ℝ) * (h₀ ^ (7 / 2 : ℝ) * x ^ ((0.001 : ℝ) * ((7 - q) / 2)))) := by
        rw [hsq, mul_assoc 54, e]
        ring
    _ ≤ x * (x ^ (1 / 2 : ℝ) * (x ^ (b * (7 / 2)) * x ^ ((0.001 : ℝ) * ((7 - q) / 2)))) := by
        refine mul_le_mul hx (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hX3) hX2)
          (mul_nonneg hX2 (mul_nonneg (Real.rpow_nonneg hh₀0.le _) hX3)) hx0.le
    _ ≤ x ^ (-qL) := hexp

/-- **The band error at `W = n + M`** is below `(n + M)^{-q_L}`. -/
lemma far_small {qL κ C' b x : ℝ} {n : ℕ} (hC' : 1 ≤ C') (hb : 0 ≤ b) (hqL : 0 ≤ qL) (hx1 : 1 ≤ x)
    (hn : Real.log ((n : ℝ) + 1) ≤ x) (hx : 2 * (qL + 3 + b) + Real.log (2 * C') ≤ κ * x) :
    ((n : ℝ) + 1) ^ 3 * (2 * (C' * x ^ (2 * b)) * Real.exp (-(κ * x ^ 2))) ≤ ((n : ℝ) + x) ^ (-qL) := by
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnx : (0 : ℝ) < (n : ℝ) + x := by linarith
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hl2 : 0 ≤ Real.log (2 * C') := Real.log_nonneg (by linarith)
  have e1 : (n : ℝ) + 1 ≤ Real.exp x := (Real.log_le_iff_le_exp hn1).1 hn
  have e1' : ((n : ℝ) + 1) ^ 3 ≤ Real.exp (3 * x) := by
    have := pow_le_pow_left₀ hn1.le e1 3
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
  have e2 : 2 * (C' * x ^ (2 * b)) ≤ Real.exp (Real.log (2 * C') + 2 * b * x) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hx0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
    nlinarith
  have hlnx : Real.log ((n : ℝ) + x) ≤ 2 * x := by
    have h1 : (n : ℝ) + x ≤ ((n : ℝ) + 1) * x := by nlinarith
    have h2 := Real.log_le_log hnx h1
    rw [Real.log_mul hn1.ne' hx0.ne'] at h2
    linarith
  have e3 : Real.exp (-qL * (2 * x)) ≤ ((n : ℝ) + x) ^ (-qL) := by
    rw [Real.rpow_def_of_pos hnx]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hexp : 3 * x + (Real.log (2 * C') + 2 * b * x) + -(κ * x ^ 2) ≤ -qL * (2 * x) := by
    have := mul_le_mul_of_nonneg_left hx hx0.le
    nlinarith
  calc ((n : ℝ) + 1) ^ 3 * (2 * (C' * x ^ (2 * b)) * Real.exp (-(κ * x ^ 2)))
      ≤ Real.exp (3 * x) * (Real.exp (Real.log (2 * C') + 2 * b * x) * Real.exp (-(κ * x ^ 2))) :=
        mul_le_mul e1' (mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le)
          (mul_nonneg (by have := Real.rpow_nonneg hx0.le (2 * b); nlinarith) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (3 * x + (Real.log (2 * C') + 2 * b * x) + -(κ * x ^ 2)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ Real.exp (-qL * (2 * x)) := Real.exp_le_exp.2 hexp
    _ ≤ ((n : ℝ) + x) ^ (-qL) := e3

/-- The exponent of `band_far` at the width `x^{2b+2}` with `‖G‖ ≤ C'x^{2b}`: at least `κx²` with `κ = c/(1 + 2C_H C')`. -/
lemma far_ratio {c CH C' b x : ℝ} (hc : 0 < c) (hCH : 0 ≤ CH) (hC' : 0 ≤ C') (hb : 0 ≤ b) (hx1 : 1 ≤ x) :
    -(c * x ^ (2 * b + 2)) / (1 + 2 * CH * (C' * x ^ (2 * b))) ≤ -(c / (1 + 2 * CH * C') * x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hxb : 0 < x ^ (2 * b) := Real.rpow_pos_of_pos hx0 _
  have hy : 1 ≤ x ^ (2 * b) := Real.one_le_rpow hx1 (by linarith)
  have hd : 0 < 1 + 2 * CH * C' := by positivity
  have hd' : 0 < 1 + 2 * CH * (C' * x ^ (2 * b)) := by positivity
  have e : x ^ (2 * b + 2) = x ^ (2 * b) * x ^ 2 := by
    rw [Real.rpow_add hx0, Real.rpow_two]
  rw [e, neg_div, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ hd hd']
  have h1 := mul_nonneg (mul_nonneg hc.le (sq_nonneg x)) (sub_nonneg.2 hy)
  rw [sq] at h1 ⊢
  nlinarith [mul_nonneg (mul_nonneg hCH hC') h1]

end QD.M6Relative
