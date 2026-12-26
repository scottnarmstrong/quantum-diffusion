module

public import QD.Lib.RpowEventually
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 14.20: polylogarithmic factors are absorbed by powers of `J`

Every bound of the proof (proof of Lemma 14.20, §14.14) holds "for `J` large": a constant times a power of `log J` times
`J^a` is below `J^b` for `a < b`, eventually.
-/

@[expose] public section

open Filter

namespace QD.Lib.M9FullCore

/-- `K (1 + log J) J^a < J^b` eventually, for `a < b`. -/
lemma eventually_log_mul_rpow_lt (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ J : ℝ in atTop, K * (1 + Real.log J) * J ^ a < J ^ b := by
  set ε := (b - a) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have h1 := QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (|K| + 1) (show a < b by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow ((|K| + 1) / ε) (show a + ε < b by linarith)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with J hJ1 hJ2 hJ
  have hJ0 : 0 < J := by linarith
  have hlog : Real.log J ≤ J ^ ε / ε := Real.log_le_rpow_div hJ0.le hε0
  have hlog0 : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hKa : K * (1 + Real.log J) * J ^ a ≤ (|K| + 1) * (1 + Real.log J) * J ^ a := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (Real.rpow_nonneg hJ0.le _)
    linarith [le_abs_self K]
  have hsplit : (|K| + 1) * (1 + Real.log J) * J ^ a ≤ (|K| + 1) * J ^ a + (|K| + 1) / ε * J ^ (a + ε) := by
    rw [Real.rpow_add hJ0]
    have hpos : 0 ≤ (|K| + 1) * J ^ a := mul_nonneg (by positivity) (Real.rpow_nonneg hJ0.le _)
    have : (|K| + 1) * (1 + Real.log J) * J ^ a = (|K| + 1) * J ^ a + (|K| + 1) * J ^ a * Real.log J := by ring
    rw [this]
    have h3 : (|K| + 1) * J ^ a * Real.log J ≤ (|K| + 1) * J ^ a * (J ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hpos
    have h4 : (|K| + 1) * J ^ a * (J ^ ε / ε) = (|K| + 1) / ε * (J ^ a * J ^ ε) := by
      field_simp
    linarith
  linarith

/-- The repeated-inverse factor `1 + ⌈3 log₂(n + 1)⌉ R²` of Lemma 14.2 with `n ≤ J^{B₃}` and `R = C J^a` is below `J^b` for
`0 ≤ a`, `2a < b`, eventually. -/
lemma eventually_endnorm_factor_lt {B₃ : ℝ} (hB₃ : 0 ≤ B₃) (C : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : 2 * a < b) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ J ^ B₃ →
      1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (C * J ^ a) ^ 2 < J ^ b := by
  set K := (4 + 3 * B₃ / Real.log 2) * C ^ 2 + 1 with hK
  filter_upwards [eventually_log_mul_rpow_lt K hab, eventually_ge_atTop (1 : ℝ)] with J hJK hJ n hn
  have hJ0 : 0 < J := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog0 : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hJB : 1 ≤ J ^ B₃ := Real.one_le_rpow hJ hB₃
  have hn1 : (n : ℝ) + 1 ≤ 2 * J ^ B₃ := by linarith
  have hlogb : Real.logb 2 ((n : ℝ) + 1) ≤ 1 + B₃ * Real.log J / Real.log 2 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 (2 * J ^ B₃) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hn1
      _ = 1 + B₃ * Real.log J / Real.log 2 := by
          rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_rpow hJ0]
          field_simp
  have hceil : (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) ≤ 4 + 3 * B₃ / Real.log 2 * Real.log J := by
    have := Int.ceil_lt_add_one (3 * Real.logb 2 ((n : ℝ) + 1))
    have e : 3 * B₃ / Real.log 2 * Real.log J = 3 * (B₃ * Real.log J / Real.log 2) := by ring
    rw [e]
    linarith
  have hR : (C * J ^ a) ^ 2 = C ^ 2 * J ^ (2 * a) := by
    rw [mul_pow, ← Real.rpow_natCast (J ^ a), ← Real.rpow_mul hJ0.le, mul_comm a]
    norm_num
  have hJa : 1 ≤ J ^ (2 * a) := Real.one_le_rpow hJ (by linarith)
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have h1 : (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (C * J ^ a) ^ 2 ≤
      (4 + 3 * B₃ / Real.log 2 * Real.log J) * (C ^ 2 * J ^ (2 * a)) := by
    rw [hR]
    exact mul_le_mul_of_nonneg_right hceil (mul_nonneg hC2 (by linarith))
  have h2 : (4 + 3 * B₃ / Real.log 2 * Real.log J) * (C ^ 2 * J ^ (2 * a)) + 1 ≤
      K * (1 + Real.log J) * J ^ (2 * a) := by
    have hB0 : 0 ≤ 3 * B₃ / Real.log 2 := by positivity
    have e : K * (1 + Real.log J) * J ^ (2 * a) = (4 + 3 * B₃ / Real.log 2) * C ^ 2 * J ^ (2 * a) +
        (4 + 3 * B₃ / Real.log 2) * C ^ 2 * J ^ (2 * a) * Real.log J + (1 + Real.log J) * J ^ (2 * a) := by
      rw [hK]
      ring
    rw [e]
    have k1 : 3 * B₃ / Real.log 2 * Real.log J * (C ^ 2 * J ^ (2 * a)) ≤
        (4 + 3 * B₃ / Real.log 2) * C ^ 2 * J ^ (2 * a) * Real.log J := by
      have : 3 * B₃ / Real.log 2 * C ^ 2 * J ^ (2 * a) * Real.log J ≤
          (4 + 3 * B₃ / Real.log 2) * C ^ 2 * J ^ (2 * a) * Real.log J := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC2)
          (by linarith)) hlog0
        linarith
      linarith
    have k2 : 1 ≤ (1 + Real.log J) * J ^ (2 * a) := by nlinarith
    nlinarith
  linarith

end QD.Lib.M9FullCore
