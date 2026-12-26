module

public import QD.Lib.RpowEventually
public import QD.Lib.LengthLarge

/-!
# Proposition 10.3: the numerical conditions on `M`

`K M^{-α}(1 + log M) < ε` for large `M`, and the failure probabilities: `N (n+M)^K e^{-cM^{0.96}} ≤ (n+M)^{-D}` for large `M`,
uniformly in `n` with `log(n+1) ≤ M^{0.95}` ("since `log(n+M) ≤ 2M^{0.95}`" ), and `e^{-cM/(1+log M)} ≤ e^{-cM^{0.96}}`.
-/

@[expose] public section

open Filter

namespace QD.Initial

/-- `K x^{-α} (1 + log x) < ε` for large real `x`. -/
lemma eventually_mul_rpow_log_lt_real (K : ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K * x ^ (-α) * (1 + Real.log x) < ε := by
  filter_upwards [QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow 2 (half_pos hα),
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt |K| (by linarith : -(α / 2) < 0) hε,
    eventually_ge_atTop (Real.exp 1)] with x h1 h2 hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have h3 : 1 + Real.log x ≤ x ^ (α / 2) := by linarith
  have e : x ^ (-α) * x ^ (α / 2) = x ^ (-(α / 2)) := by rw [← Real.rpow_add hx0]; ring_nf
  calc K * x ^ (-α) * (1 + Real.log x) ≤ |K| * x ^ (-α) * (1 + Real.log x) := by
        gcongr
        exact le_abs_self K
    _ ≤ |K| * x ^ (-α) * x ^ (α / 2) := by gcongr
    _ = |K| * x ^ (-(α / 2)) := by rw [mul_assoc, e]
    _ < ε := h2

/-- `K M^{-α} (1 + log M) < ε` for large `M`. -/
lemma eventually_mul_rpow_log_lt (K : ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, K * (M : ℝ) ^ (-α) * (1 + Real.log M) < ε :=
  tendsto_natCast_atTop_atTop.eventually (eventually_mul_rpow_log_lt_real K hα hε)

/-- `C M^{-a} (1 + log M) < M^{-b}` for large `M`, when `b < a`. -/
lemma eventually_lt_rpow (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-a) * (1 + Real.log M) < (M : ℝ) ^ (-b) := by
  filter_upwards [eventually_mul_rpow_log_lt C (sub_pos.2 hab) one_pos, eventually_ge_atTop 1] with M h hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have e : (M : ℝ) ^ (-a) = (M : ℝ) ^ (-(a - b)) * (M : ℝ) ^ (-b) := by rw [← Real.rpow_add hM0]; ring_nf
  have hb := Real.rpow_pos_of_pos hM0 (-b)
  calc C * (M : ℝ) ^ (-a) * (1 + Real.log M) = C * (M : ℝ) ^ (-(a - b)) * (1 + Real.log M) * (M : ℝ) ^ (-b) := by
        rw [e]; ring
    _ < 1 * (M : ℝ) ^ (-b) := mul_lt_mul_of_pos_right h hb
    _ = (M : ℝ) ^ (-b) := one_mul _

/-- `C M^{-a} < M^{-b}` for large `M`, when `b < a`. -/
lemma eventually_lt_rpow' (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ M : ℕ in atTop, C * (M : ℝ) ^ (-a) < (M : ℝ) ^ (-b) := by
  filter_upwards [eventually_lt_rpow |C| hab, eventually_ge_atTop 1] with M h hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hl : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hp := Real.rpow_nonneg (zero_le_one.trans hM1) (-a)
  calc C * (M : ℝ) ^ (-a) ≤ |C| * (M : ℝ) ^ (-a) * (1 + Real.log M) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self C) hp
        nlinarith [mul_nonneg (abs_nonneg C) hp]
    _ < _ := h

/-- `log(n + M) ≤ 3 M^{0.95}` when `log(n+1) ≤ M^{0.95}` and `M ≥ 1`. -/
lemma log_add_le_three {n M : ℕ} (hM : 1 ≤ M) (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    Real.log ((n : ℝ) + M) ≤ 3 * (M : ℝ) ^ (0.95 : ℝ) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hle : (n : ℝ) + M ≤ (n + 1) * M := by nlinarith
  have hlogM : Real.log M ≤ 2 * (M : ℝ) ^ (0.95 : ℝ) := by
    have h := Real.log_le_rpow_div (zero_le_one.trans hM1) (show (0 : ℝ) < 0.95 by norm_num)
    have h1 : 0 ≤ (M : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hM1) _
    calc Real.log M ≤ (M : ℝ) ^ (0.95 : ℝ) / 0.95 := h
      _ ≤ 2 * (M : ℝ) ^ (0.95 : ℝ) := by rw [div_le_iff₀ (by norm_num)]; nlinarith
  calc Real.log ((n : ℝ) + M) ≤ Real.log (((n : ℝ) + 1) * M) := Real.log_le_log (by linarith) hle
    _ = Real.log ((n : ℝ) + 1) + Real.log M := Real.log_mul (by linarith) (by linarith)
    _ ≤ 3 * (M : ℝ) ^ (0.95 : ℝ) := by linarith

/-- **The failure probabilities**: `N (n+M)^K e^{-cM^{0.96}} ≤ (n+M)^{-D}` for large `M`, uniformly in `n` with
`log(n+1) ≤ M^{0.95}`. -/
lemma eventually_prob_le (N K D : ℝ) {c : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hD : 0 ≤ D) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
      N * ((n : ℝ) + M) ^ K * Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))) ≤ ((n : ℝ) + M) ^ (-D) := by
  have h01 : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.01 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h01.eventually_ge_atTop ((3 * (K + D) + |Real.log N|) / c), eventually_ge_atTop 1]
    with M hM01 hM n hn
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hM0 : (0 : ℝ) < M := one_pos.trans_le hM1
  have hnM : (0 : ℝ) < n + M := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hM0
  have hlog := log_add_le_three hM hn
  have h95 : (1 : ℝ) ≤ (M : ℝ) ^ (0.95 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have e96 : (M : ℝ) ^ (0.96 : ℝ) = (M : ℝ) ^ (0.01 : ℝ) * (M : ℝ) ^ (0.95 : ℝ) := by
    rw [← Real.rpow_add hM0]; norm_num
  have hcm : 3 * (K + D) + |Real.log N| ≤ c * (M : ℝ) ^ (0.01 : ℝ) := by
    rw [div_le_iff₀ hc] at hM01
    linarith
  have key : Real.log N + (K + D) * Real.log ((n : ℝ) + M) ≤ c * (M : ℝ) ^ (0.96 : ℝ) := by
    have h1 : (K + D) * Real.log ((n : ℝ) + M) ≤ (K + D) * (3 * (M : ℝ) ^ (0.95 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    have h2 : Real.log N ≤ |Real.log N| * (M : ℝ) ^ (0.95 : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h95)
    have h3 : (3 * (K + D) + |Real.log N|) * (M : ℝ) ^ (0.95 : ℝ) ≤ c * (M : ℝ) ^ (0.96 : ℝ) := by
      rw [e96, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcm (zero_le_one.trans h95)
    nlinarith
  rw [Real.rpow_def_of_pos hnM, Real.rpow_def_of_pos hnM, ← Real.exp_log hN, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  nlinarith

/-- `e^{-cM/(1+log M)} ≤ e^{-cM^{0.96}}` for large `M`. -/
lemma eventually_exp_le (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ M : ℕ in atTop, Real.exp (-(c * M / (1 + Real.log M))) ≤ Real.exp (-(c * (M : ℝ) ^ (0.96 : ℝ))) := by
  filter_upwards [eventually_lt_rpow 1 (show (0 : ℝ) < 0.04 by norm_num), eventually_ge_atTop 1] with M h hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hM0 : (0 : ℝ) < M := one_pos.trans_le hM1
  have hl : 0 < 1 + Real.log M := by linarith [Real.log_nonneg hM1]
  rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hl]
  rw [neg_zero, Real.rpow_zero, one_mul] at h
  have h96 : (M : ℝ) ^ (0.96 : ℝ) * (1 + Real.log M) ≤ M := by
    have h4 : (M : ℝ) ^ (0.96 : ℝ) * (M : ℝ) ^ (0.04 : ℝ) = M := by
      rw [← Real.rpow_add hM0]; norm_num
    have h5 : (M : ℝ) ^ (-(0.04 : ℝ)) * (M : ℝ) ^ (0.04 : ℝ) = 1 := by
      rw [← Real.rpow_add hM0]; norm_num
    have h6 : 1 + Real.log M ≤ (M : ℝ) ^ (0.04 : ℝ) := by
      have hp := Real.rpow_pos_of_pos hM0 (0.04 : ℝ)
      have := mul_lt_mul_of_pos_right h hp
      have e2 : (M : ℝ) ^ (-(0.04 : ℝ)) * (1 + Real.log M) * (M : ℝ) ^ (0.04 : ℝ) = 1 + Real.log M := by
        rw [mul_assoc, mul_comm (1 + Real.log M), ← mul_assoc, h5, one_mul]
      linarith
    calc (M : ℝ) ^ (0.96 : ℝ) * (1 + Real.log M) ≤ (M : ℝ) ^ (0.96 : ℝ) * (M : ℝ) ^ (0.04 : ℝ) :=
          mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hM0.le _)
      _ = M := h4
  nlinarith

end QD.Initial
