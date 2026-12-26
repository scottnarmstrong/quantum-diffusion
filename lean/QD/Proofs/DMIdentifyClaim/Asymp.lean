module

public import QD.Defs.M10.Coupling
public import QD.Lib.DMIdentifyShared
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `DMIdentifyClaim`: the size of the cut error

proof of Proposition 17.2 ("the change in (17.25) is at most `Cr^C exp(-cr²/√log r)`. Here
`b_n ≤ C√log r` by Proposition 15.1"). On the cube of side `n = ⌈r⁴⌉` at `η = r^{-2}`, with a distance `R ≥ r⁴/4` to the
complement, the bound `C n⁴ b_n η^{-2} e^{-cRη/b_n}` of (15.1) is at most `96 C B₀ r^{21} e^{-c r/(24 B₀)}`,
`B₀ = |C_D| + 1` (here `b_n ≤ 6 B₀ r`, cruder than the paper's `√log r` and enough), and `r^k e^{-c₀ r} → 0`.
-/

@[expose] public section

open Filter Topology

namespace QD.DMIdentifyClaim

open QD.Lib.DMIdentifyShared

/-- **The bound of (15.1) on the cube of side `⌈r⁴⌉`** at `η = r^{-2}`, distance `R ≥ r⁴/4`, is
`≤ 96 C B₀ r^{21} e^{-c₀ r}`. -/
lemma cut_bound_le {C c CD r R : ℝ} {M : ℕ} (hC : 0 < C) (hc : 0 < c) (hM : 1 ≤ M) (hr : 1 ≤ r)
    (hR : r ^ 4 / 4 ≤ R) :
    C * (⌈r ^ 4⌉₊ : ℝ) ^ 4 * cutBound CD ⌈r ^ 4⌉₊ M * ((r ^ 2)⁻¹) ^ (-2 : ℤ) *
        Real.exp (-(c * R * (r ^ 2)⁻¹ / cutBound CD ⌈r ^ 4⌉₊ M)) ≤
      96 * C * (|CD| + 1) * r ^ 21 * Real.exp (-(c / (24 * (|CD| + 1)) * r)) := by
  set n := ⌈r ^ 4⌉₊ with hn
  set bn := cutBound CD n M with hbn
  set B₀ := |CD| + 1 with hB₀
  have hr0 : 0 < r := one_pos.trans_le hr
  have hB₀0 : 0 < B₀ := by positivity
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hr
  have hn1 : r ^ 4 ≤ (n : ℝ) := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ 2 * r ^ 4 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ r ^ 4)
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hη : ((r ^ 2)⁻¹) ^ (-2 : ℤ) = r ^ 4 := by
    rw [inv_zpow', neg_neg]
    norm_num
    ring
  rw [hη]
  have hRhs0 : 0 ≤ 96 * C * B₀ * r ^ 21 * Real.exp (-(c / (24 * B₀) * r)) := by positivity
  by_cases hb : bn ≤ 0
  · refine le_trans ?_ hRhs0
    have h1 : 0 ≤ C * (n : ℝ) ^ 4 := by positivity
    have h2 : C * (n : ℝ) ^ 4 * bn ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hb
    have h3 : 0 ≤ r ^ 4 * Real.exp (-(c * R * (r ^ 2)⁻¹ / bn)) := by positivity
    nlinarith
  push Not at hb
  have hCD : 0 < CD := by
    by_contra k
    push Not at k
    have : bn ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k (by positivity)
    linarith
  -- `b_n ≤ 6 B₀ r`
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog : Real.log n ≤ 4 * r := by
    have h1 : Real.log n ≤ Real.log (2 * r ^ 4) := Real.log_le_log hnpos hn2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    have h3 := Real.log_le_sub_one_of_pos hr0
    push_cast at h1
    linarith
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hq : Real.log n / M ≤ Real.log n := div_le_self hlog0 hM'
  have hsq : √(Real.log n / M) ≤ 1 + Real.log n / M := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [div_nonneg hlog0 (by positivity : (0 : ℝ) ≤ M)]
  have hbn : bn ≤ 6 * B₀ * r := by
    have h1 : bn = CD * (1 + √(Real.log n / M)) := rfl
    have h2 : CD ≤ B₀ := by rw [hB₀]; linarith [le_abs_self CD]
    rw [h1]
    calc CD * (1 + √(Real.log n / M)) ≤ B₀ * (2 + 4 * r) := by
          refine mul_le_mul h2 (by linarith) (by positivity) hB₀0.le
      _ ≤ 6 * B₀ * r := by nlinarith
  -- the exponential
  have hRη : r ^ 2 / 4 ≤ R * (r ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.exp (-(c * R * (r ^ 2)⁻¹ / bn)) ≤ Real.exp (-(c / (24 * B₀) * r)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hnum : c * (r ^ 2 / 4) ≤ c * R * (r ^ 2)⁻¹ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hRη hc.le
    have hnum0 : 0 ≤ c * R * (r ^ 2)⁻¹ := le_trans (by positivity) hnum
    calc c / (24 * B₀) * r = c * (r ^ 2 / 4) / (6 * B₀ * r) := by
          field_simp
          ring
      _ ≤ c * R * (r ^ 2)⁻¹ / (6 * B₀ * r) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ c * R * (r ^ 2)⁻¹ / bn := div_le_div_of_nonneg_left hnum0 hb hbn
  have hn4 : (n : ℝ) ^ 4 ≤ (2 * r ^ 4) ^ 4 := pow_le_pow_left₀ hnpos.le hn2 4
  calc C * (n : ℝ) ^ 4 * bn * r ^ 4 * Real.exp (-(c * R * (r ^ 2)⁻¹ / bn))
      ≤ C * (2 * r ^ 4) ^ 4 * (6 * B₀ * r) * r ^ 4 * Real.exp (-(c / (24 * B₀) * r)) := by
        gcongr
    _ = 96 * C * B₀ * r ^ 21 * Real.exp (-(c / (24 * B₀) * r)) := by ring

end QD.DMIdentifyClaim
