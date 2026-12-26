module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 11.1, Step 3: the sum of the conditional failure bounds

Source: ("The sum of the conditional failure bounds is at most
`Cn³exp(-cMJ²R⁴) + 3exp(-J^{0.00004}) ≤ exp(-J^{0.00003})`"). With at most two upper parameters the path norms of
Lemma 11.2 enter twice. We use `n ≤ e^R` (from `log(n + M) ≤ R`), `M, R ≥ 1`, `R ≤ J`, `J ≥ 8^{100000}` and
`cJ ≥ |log 4C| + 4`.
-/

@[expose] public section

namespace QD.Propagation

/-- `3 e^{-J^{0.00004}} ≤ e^{-J^{0.00003}}/2` for `J ≥ 8^{100000}`. -/
lemma three_exp_le {J : ℝ} (hJ : (8 : ℝ) ^ (100000 : ℕ) ≤ J) :
    3 * Real.exp (-(J ^ (0.00004 : ℝ))) ≤ Real.exp (-(J ^ (0.00003 : ℝ))) / 2 := by
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (100000 : ℕ) := by positivity
  have hJ0 : 0 < J := h8.trans_le hJ
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by norm_num)) hJ
  have hsplit : J ^ (0.00004 : ℝ) = J ^ (0.00001 : ℝ) * J ^ (0.00003 : ℝ) := by
    rw [← Real.rpow_add hJ0]; norm_num
  have hroot : (8 : ℝ) ≤ J ^ (0.00001 : ℝ) := by
    have e : ((8 : ℝ) ^ (100000 : ℕ)) ^ (0.00001 : ℝ) = 8 := by
      rw [show (0.00001 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← e]
    exact Real.rpow_le_rpow h8.le hJ (by norm_num)
  have ha : 1 ≤ J ^ (0.00003 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  set a := J ^ (0.00003 : ℝ)
  set r := J ^ (0.00001 : ℝ)
  have hgap : 7 ≤ r * a - a := by nlinarith
  have h6 : (6 : ℝ) ≤ Real.exp (r * a - a) := by
    have := Real.add_one_le_exp (r * a - a)
    linarith
  have key : 6 * Real.exp (-(r * a)) ≤ Real.exp (-a) := by
    calc 6 * Real.exp (-(r * a)) ≤ Real.exp (r * a - a) * Real.exp (-(r * a)) := by gcongr
      _ = Real.exp (-a) := by rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  linarith

/-- `2Cn³e^{-cMJ²R⁴} ≤ e^{-J^{0.00003}}/2`. -/
lemma two_pathNorm_le {C c J R M n : ℝ} (hC : 0 < C) (hc : 0 < c) (hJc : (|Real.log (4 * C)| + 4) / c ≤ J)
    (hJ1 : 1 ≤ J) (hM : 1 ≤ M) (hR : 1 ≤ R) (hn0 : 0 ≤ n) (hn : n ≤ Real.exp R) :
    2 * (C * n ^ 3 * Real.exp (-(c * M * J ^ 2 * R ^ 4))) ≤ Real.exp (-(J ^ (0.00003 : ℝ))) / 2 := by
  set L := |Real.log (4 * C)|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hlog : Real.log (4 * C) ≤ L := le_abs_self _
  have hcJ : L + 4 ≤ c * J := by
    have := (div_le_iff₀ hc).1 hJc
    linarith
  have ha : J ^ (0.00003 : ℝ) ≤ J := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (0.00003 : ℝ) ≤ 1 by norm_num)
  have hJR : 1 ≤ J * R := one_le_mul_of_one_le_of_one_le hJ1 hR
  have hR4 : R ≤ M * R ^ 4 := by
    have h1 : R ≤ R ^ 4 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h2 : R ^ 4 ≤ M * R ^ 4 := le_mul_of_one_le_left (by positivity) hM
    linarith
  -- the exponent
  have hexp : Real.log (4 * C) + 3 * R + J ^ (0.00003 : ℝ) ≤ c * M * J ^ 2 * R ^ 4 := by
    have e1 : c * J ^ 2 * R ≤ c * M * J ^ 2 * R ^ 4 := by
      have : c * J ^ 2 * R = (c * J ^ 2) * R := rfl
      have h := mul_le_mul_of_nonneg_left hR4 (show 0 ≤ c * J ^ 2 by positivity)
      nlinarith
    have e2 : (L + 4) * (J * R) ≤ c * J ^ 2 * R := by
      have h := mul_le_mul_of_nonneg_right hcJ (show 0 ≤ J * R by positivity)
      nlinarith
    have e3 : L + 3 * R + J ≤ (L + 4) * (J * R) := by
      have hRJR : R ≤ J * R := le_mul_of_one_le_left (by linarith) hJ1
      have hJJR : J ≤ J * R := le_mul_of_one_le_right (by linarith) hR
      nlinarith
    linarith
  have hn3 : n ^ 3 ≤ Real.exp (3 * R) := by
    calc n ^ 3 ≤ Real.exp R ^ 3 := pow_le_pow_left₀ hn0 hn 3
      _ = Real.exp (3 * R) := by rw [← Real.exp_nat_mul]; norm_num
  have h4C : 4 * C = Real.exp (Real.log (4 * C)) := (Real.exp_log (by positivity)).symm
  calc 2 * (C * n ^ 3 * Real.exp (-(c * M * J ^ 2 * R ^ 4)))
      ≤ 2 * (C * Real.exp (3 * R) * Real.exp (-(c * M * J ^ 2 * R ^ 4))) := by gcongr
    _ = Real.exp (Real.log (4 * C) + (3 * R + -(c * M * J ^ 2 * R ^ 4))) / 2 := by
        rw [Real.exp_add, Real.exp_add, ← h4C]; ring
    _ ≤ Real.exp (-(J ^ (0.00003 : ℝ))) / 2 := by
        gcongr
        linarith

/-- **The sum of the failure bounds.** -/
lemma failure_sum_le {C c J R M n : ℝ} (hC : 0 < C) (hc : 0 < c) (hJc : (|Real.log (4 * C)| + 4) / c ≤ J)
    (hJ : (8 : ℝ) ^ (100000 : ℕ) ≤ J) (hM : 1 ≤ M) (hR : 1 ≤ R) (hn0 : 0 ≤ n) (hn : n ≤ Real.exp R) :
    3 * Real.exp (-(J ^ (0.00004 : ℝ))) + 2 * (C * n ^ 3 * Real.exp (-(c * M * J ^ 2 * R ^ 4))) ≤
      Real.exp (-(J ^ (0.00003 : ℝ))) := by
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by norm_num)) hJ
  have h1 := three_exp_le hJ
  have h2 := two_pathNorm_le hC hc hJc hJ1 hM hR hn0 hn
  linarith

end QD.Propagation
