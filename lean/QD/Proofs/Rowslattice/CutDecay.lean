module

public import QD.Defs.M10.Coupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 18.2, piece (a): the cut error is smaller than every power of `r`

"changes the product tested against `f_r` by less than every fixed inverse power of `r` …
Indeed, `nη ≥ r² J^{-ν₁}`, `b_n ≤ C_D(1 + √log n)` in that estimate". For the cube of side `n = ⌈r⁴⌉`, `η ≥ r⁻³`, `η ≤ 1` and
`R ≥ n/3`, the bound `C n⁴ b_n η⁻² exp(-cRη/b_n)` of (15.1) is at most `r^{-K}` for every `K` and large `r`.
-/

@[expose] public section

open Filter Topology

namespace QD.Rowslattice

/-- `b_n ≤ 7 C_D r^{1/8}` for `n = ⌈r⁴⌉`. -/
lemma cutBound_ceil_le {CD r : ℝ} (hCD : 0 ≤ CD) (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) :
    cutBound CD ⌈r ^ 4⌉₊ M ≤ 7 * CD * r ^ (1 / 8 : ℝ) := by
  set n := ⌈r ^ 4⌉₊
  have hr0 : 0 ≤ r := by linarith
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hr
  have hn1 : (1 : ℝ) ≤ n := hr4.trans (Nat.le_ceil _)
  have hn2 : (n : ℝ) ≤ 2 * r ^ 4 := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hr4)
    linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogM : Real.log n / M ≤ Real.log n := div_le_self hlog0 (by exact_mod_cast hM)
  have hlog : Real.log n ≤ 32 * r ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := n) (by positivity) (ε := 1 / 16) (by norm_num)
    have h2 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (2 * r ^ 4) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
    have h3 : (2 * r ^ 4 : ℝ) ^ (1 / 16 : ℝ) = 2 ^ (1 / 16 : ℝ) * r ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr0]
      norm_num
    have h4 : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h5 : 0 ≤ r ^ (1 / 4 : ℝ) := Real.rpow_nonneg hr0 _
    calc Real.log n ≤ (n : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) := h1
      _ ≤ (2 * r ^ 4) ^ (1 / 16 : ℝ) / (1 / 16) := by gcongr
      _ = 16 * (2 ^ (1 / 16 : ℝ) * r ^ (1 / 4 : ℝ)) := by rw [h3]; ring
      _ ≤ 16 * (2 * r ^ (1 / 4 : ℝ)) := by gcongr
      _ = 32 * r ^ (1 / 4 : ℝ) := by ring
  have hsq : √(Real.log n / M) ≤ 6 * r ^ (1 / 8 : ℝ) := by
    have e : √(32 * r ^ (1 / 4 : ℝ)) = √32 * r ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr0]
      norm_num
    have h32 : √(32 : ℝ) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc √(Real.log n / M) ≤ √(32 * r ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt (hlogM.trans hlog)
      _ = √32 * r ^ (1 / 8 : ℝ) := e
      _ ≤ 6 * r ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hr0 _)
  have hr8 : 1 ≤ r ^ (1 / 8 : ℝ) := Real.one_le_rpow hr (by norm_num)
  rw [cutBound]
  nlinarith

/-- **The cut error is below every power**: for large `r`, every `M ≥ 1`, `r⁻³ ≤ η ≤ 1` and `R ≥ n/3` (`n = ⌈r⁴⌉`),
`C n⁴ b_n η⁻² exp(-cRη/b_n) ≤ r^{-K}`. -/
lemma eventually_cut_le (C c CD K : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hCD : 0 < CD) :
    ∀ᶠ r : ℝ in atTop, ∀ M : ℕ, 1 ≤ M → ∀ η R : ℝ, r ^ (-3 : ℝ) ≤ η → η ≤ 1 → (⌈r ^ 4⌉₊ : ℝ) / 3 ≤ R →
      C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 * cutBound CD ⌈r ^ 4⌉₊ M * η ^ (-2 : ℤ) *
        Real.exp (-(c * R * η / cutBound CD ⌈r ^ 4⌉₊ M)) ≤ r ^ (-K) := by
  set b : ℝ := c / (21 * CD) with hb
  have hb0 : 0 < b := div_pos hc (by positivity)
  set A : ℝ := 112 * C * CD with hA
  have hA0 : 0 ≤ A := by positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * (23 + K)) b hb0).comp Real.tendsto_sqrt_atTop
  have hev : ∀ᶠ r : ℝ in atTop, √r ^ (2 * (23 + K)) * Real.exp (-b * √r) ≤ 1 / (A + 1) :=
    ht.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev, eventually_ge_atTop (2 : ℝ)] with r hr hr2 M hM η R hη hη1 hR
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  set n := ⌈r ^ 4⌉₊
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hr1
  have hn0 : r ^ 4 ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * r ^ 4 := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hr4)
    linarith
  set bn := cutBound CD n M
  have hbn0 : CD ≤ bn := by
    simp only [bn, cutBound]
    nlinarith [Real.sqrt_nonneg (Real.log n / M)]
  have hbnpos : 0 < bn := hCD.trans_le hbn0
  have hbn : bn ≤ 7 * CD * r ^ (1 / 8 : ℝ) := cutBound_ceil_le hCD.le hr1 hM
  have hηpos : 0 < η := (Real.rpow_pos_of_pos hr0 _).trans_le hη
  -- the exponent
  have hr78 : r ^ (1 / 2 : ℝ) * r ^ (1 / 8 : ℝ) ≤ r ^ (4 : ℝ) * r ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hexpo : b * √r ≤ c * R * η / bn := by
    rw [le_div_iff₀ hbnpos, Real.sqrt_eq_rpow]
    have k1 : c * (r ^ (4 : ℝ) / 3) * r ^ (-3 : ℝ) ≤ c * R * η := by
      have : r ^ (4 : ℝ) / 3 ≤ R := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith
      have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ r ^ (4 : ℝ) / 3).trans this
      exact mul_le_mul (mul_le_mul_of_nonneg_left this hc.le) hη (Real.rpow_nonneg hr0.le _) (by positivity)
    have k2 : b * r ^ (1 / 2 : ℝ) * bn ≤ b * r ^ (1 / 2 : ℝ) * (7 * CD * r ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbn (by positivity)
    have k3 : b * r ^ (1 / 2 : ℝ) * (7 * CD * r ^ (1 / 8 : ℝ)) = c / 3 * (r ^ (1 / 2 : ℝ) * r ^ (1 / 8 : ℝ)) := by
      rw [hb]
      field_simp
      ring
    have k4 : c / 3 * (r ^ (1 / 2 : ℝ) * r ^ (1 / 8 : ℝ)) ≤ c / 3 * (r ^ (4 : ℝ) * r ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hr78 (by positivity)
    nlinarith
  have hexp : Real.exp (-(c * R * η / bn)) ≤ Real.exp (-b * √r) := by
    rw [Real.exp_le_exp]
    linarith
  -- the prefactor
  have hη2 : η ^ (-2 : ℤ) ≤ r ^ (6 : ℝ) := by
    rw [zpow_neg, zpow_two, ← sq]
    have : (r ^ (-3 : ℝ)) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hη 2
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    calc (r ^ (6 : ℝ))⁻¹ = (r ^ (-3 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_neg hr0.le]
          norm_num
      _ ≤ η ^ 2 := this
  have hn4 : (n : ℝ) ^ 4 ≤ 16 * r ^ (16 : ℝ) := by
    have : (n : ℝ) ^ 4 ≤ (2 * r ^ 4) ^ 4 := pow_le_pow_left₀ (by positivity) hn2 4
    have e : r ^ (16 : ℝ) = (r ^ 4) ^ 4 := by
      rw [← pow_mul, ← Real.rpow_natCast]
      norm_num
    rw [e]
    linarith [show (2 * r ^ 4) ^ 4 = 16 * (r ^ 4) ^ 4 by ring]
  have hr8 : r ^ (1 / 8 : ℝ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hpre : C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) ≤ A * r ^ (23 : ℝ) := by
    have e : r ^ (23 : ℝ) = r ^ (16 : ℝ) * r ^ (1 : ℝ) * r ^ (6 : ℝ) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      norm_num
    rw [e, hA]
    have k1 : bn ≤ 7 * CD * r ^ (1 : ℝ) := hbn.trans (mul_le_mul_of_nonneg_left hr8 (by positivity))
    calc C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) ≤ C * (16 * r ^ (16 : ℝ)) * (7 * CD * r ^ (1 : ℝ)) * r ^ (6 : ℝ) := by
          gcongr
      _ = 112 * C * CD * (r ^ (16 : ℝ) * r ^ (1 : ℝ) * r ^ (6 : ℝ)) := by ring
  -- the conclusion
  have hfin : r ^ (23 : ℝ) * Real.exp (-b * √r) * r ^ K ≤ 1 / (A + 1) := by
    have e : √r ^ (2 * (23 + K)) = r ^ (23 : ℝ) * r ^ K := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
      ring_nf
    rw [e] at hr
    linarith [hr, show r ^ (23 : ℝ) * Real.exp (-b * √r) * r ^ K = r ^ (23 : ℝ) * r ^ K * Real.exp (-b * √r) by ring]
  have hrK : 0 < r ^ K := Real.rpow_pos_of_pos hr0 K
  have hgoal : A * r ^ (23 : ℝ) * Real.exp (-b * √r) ≤ r ^ (-K) := by
    have : A * (r ^ (23 : ℝ) * Real.exp (-b * √r) * r ^ K) ≤ A * (1 / (A + 1)) :=
      mul_le_mul_of_nonneg_left hfin hA0
    have h2 : A * (1 / (A + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    rw [Real.rpow_neg hr0.le]
    calc A * r ^ (23 : ℝ) * Real.exp (-b * √r) = A * (r ^ (23 : ℝ) * Real.exp (-b * √r) * r ^ K) / r ^ K := by
          field_simp
      _ ≤ 1 / r ^ K := by gcongr; linarith
      _ = (r ^ K)⁻¹ := one_div _
  calc C * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(c * R * η / bn))
      ≤ A * r ^ (23 : ℝ) * Real.exp (-b * √r) :=
        mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)
    _ ≤ r ^ (-K) := hgoal

end QD.Rowslattice
