module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Lemma 14.10: the numerical estimates

The sizes of the mesh, of the degree of the polynomial inverses and of the ranges, for large `J_-`
(proof of Lemma 14.10: "A mesh of `⌈n^{c'+N₀+12}⌉` equal steps suffices", "A polynomial of degree `O_N(1 + log n)`
gives accuracy `n^{-N}`", "which fits within the stated radii in both cases").
-/

public section

open Filter Real

namespace QD.M9Locality

lemma eventually_log_le_rpow {r : ℝ} (hr : 0 < r) (a b : ℝ) : ∀ᶠ J : ℝ in atTop, a * log J + b ≤ J ^ r := by
  have ha : (0 : ℝ) < 1 / (2 * (|a| + 1)) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hr).def ha, (tendsto_rpow_atTop hr).eventually_ge_atTop (2 * |b|),
    eventually_ge_atTop (1 : ℝ)] with J h1 h2 h3
  have hlog : 0 ≤ log J := log_nonneg h3
  have hJ : 0 ≤ J ^ r := rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hJ, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity)] at h1
  have h4 : a * log J ≤ (|a| + 1) * log J := mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) hlog
  linarith [le_abs_self b]

/-- The conditions on the length used in the proof hold eventually. -/
lemma eventually_large (C Cf ε₀ N₀ c' Cg Cs : ℝ) {cE γ : ℝ} (hcE : 0 < cE) (hγ : 0 < γ) :
    ∀ᶠ J : ℝ in atTop, 100 ≤ J ∧ 3 * C ≤ J ∧ Cf ≤ J ∧ 2 / ε₀ ≤ J ∧
      log 2 + 3 * log J + N₀ * J ^ (1 / 2 : ℝ) ≤ cE * J / 3 ∧ 12 * N₀ / c' + 40 + 2 * Cg ≤ J ∧
      12 * N₀ / c' * Cs * log J + (38 + 2 * Cg) ≤ J ^ (γ / 4) := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (3 * C), eventually_ge_atTop Cf,
    eventually_ge_atTop (2 / ε₀), eventually_log_le_rpow one_pos (18 / cE) (6 * log 2 / cE),
    (tendsto_rpow_atTop (one_half_pos (α := ℝ))).eventually_ge_atTop (6 * N₀ / cE),
    eventually_ge_atTop (12 * N₀ / c' + 40 + 2 * Cg),
    eventually_log_le_rpow (div_pos hγ four_pos) (12 * N₀ / c' * Cs) (38 + 2 * Cg)] with J h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, h4, ?_, h7, h8⟩
  have hJ : 0 < J := by linarith
  set x := J ^ (1 / 2 : ℝ) with hx
  have hx0 : 0 ≤ x := rpow_nonneg hJ.le _
  have hxx : x * x = J := by
    rw [hx, ← rpow_add hJ]
    norm_num
  rw [rpow_one] at h5
  have h9 : 18 * log J + 6 * log 2 ≤ cE * J := by
    have := mul_le_mul_of_nonneg_left h5 hcE.le
    have e : cE * (18 / cE * log J + 6 * log 2 / cE) = 18 * log J + 6 * log 2 := by field_simp
    linarith
  have h10 : 6 * N₀ ≤ cE * x := by
    have := mul_le_mul_of_nonneg_left h6 hcE.le
    have e : cE * (6 * N₀ / cE) = 6 * N₀ := by field_simp
    linarith
  have h11 : 6 * N₀ * x ≤ cE * J := by
    have := mul_le_mul_of_nonneg_right h10 hx0
    rw [mul_assoc cE, hxx] at this
    exact this
  linarith

/-- The degree of the polynomial inverses. -/
lemma degree_bounds {N₀ c' n : ℝ} (hN : 0 ≤ N₀) (hc : 0 < c') (hn : 1 ≤ n) :
    exp (-(c' * ((⌈N₀ * log n / c'⌉₊ + 1 : ℕ) : ℝ))) ≤ n ^ (-N₀) ∧
      ((⌈N₀ * log n / c'⌉₊ + 1 : ℕ) : ℝ) ≤ N₀ * log n / c' + 2 := by
  have h0 : 0 ≤ N₀ * log n / c' := div_nonneg (mul_nonneg hN (log_nonneg hn)) hc.le
  have h1 := Nat.le_ceil (N₀ * log n / c')
  have h2 := Nat.ceil_lt_add_one h0
  push_cast
  refine ⟨?_, by linarith⟩
  rw [rpow_def_of_pos (by linarith)]
  refine exp_le_exp.2 ?_
  rw [div_le_iff₀ hc] at h1
  linarith

/-- Case (i): the error of the resolvent from the conjugation. -/
lemma combes_error {J N₀ n cE : ℝ} (hJ : 100 ≤ J) (hn : 1 ≤ n) (hcE : 0 < cE) (hN : 0 ≤ N₀)
    (hlog : log n ≤ J ^ (1 / 2 : ℝ)) (h : log 2 + 3 * log J + N₀ * J ^ (1 / 2 : ℝ) ≤ cE * J / 3) :
    2 * J ^ (3 : ℝ) * exp (-(cE * J ^ (5 : ℝ)) / (1 + 2 * J * J ^ (3 : ℝ))) ≤ n ^ (-N₀) := by
  have hJ0 : 0 < J := by linarith
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_natCast]
  have h1 : cE * J / 3 ≤ cE * J ^ 5 / (1 + 2 * J * J ^ 3) := by
    have h4 : (1 : ℝ) ≤ J ^ 4 := one_le_pow₀ (by linarith)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left (show 1 + 2 * J * J ^ 3 ≤ 3 * J ^ 4 by linarith)
      (mul_nonneg hcE.le hJ0.le)
    linear_combination this
  have h2 : 2 * J ^ 3 = exp (log 2 + 3 * log J) := by
    rw [exp_add, exp_log two_pos, show (3 : ℝ) * log J = log (J ^ 3) by rw [log_pow]; norm_num,
      exp_log (pow_pos hJ0 _)]
  rw [h2, ← exp_add, rpow_def_of_pos (by linarith), neg_div]
  refine exp_le_exp.2 ?_
  have h3 := mul_le_mul_of_nonneg_left hlog hN
  linarith

/-- The range of the changes is within the radius of case (i). -/
lemma radius_one {J a b L : ℝ} (hJ : 100 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : L ≤ J) (h : a + b + 2 ≤ J) :
    J ^ (5 : ℝ) * (a * L + b) ≤ J ^ (8 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have e : J ^ (8 : ℝ) = J ^ (5 : ℝ) * J ^ (3 : ℝ) := by
    rw [← rpow_add hJ0]; norm_num
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hJ0.le _)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h1 := mul_le_mul_of_nonneg_left hL ha
  have h2 : (a + b + 2) * J ≤ J * J := mul_le_mul_of_nonneg_right h hJ0.le
  have h3 : J ^ 2 ≤ J ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : b ≤ b * J := le_mul_of_one_le_right hb (by linarith)
  linear_combination h1 + h2 + h3 + h4 + 2 * hJ0.le

/-- The mesh: the step, and the sum of the errors over all steps. -/
lemma mesh_bounds {B t δ e h : ℝ} (hB : 100 ≤ B) (ht : 1 ≤ t) (hh : B ^ 50 * t ≤ h) (hh' : h ≤ 2 * (B ^ 50 * t))
    (hδ : δ = 14 * B / h) (he : e = (B ^ 100 * t ^ 2)⁻¹) :
    δ ≤ (B ^ 20)⁻¹ ∧ B * (2 * h * (B ^ 42 * (e + δ ^ 2))) ≤ t⁻¹ := by
  have hB0 : 0 < B := by linarith
  have ht0 : 0 < t := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have h29 : (14 : ℝ) ≤ B ^ 29 := (show (14 : ℝ) ≤ B by linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h5 : (396 : ℝ) ≤ B ^ 5 := by
    have : (100 : ℝ) ^ 5 ≤ B ^ 5 := pow_le_pow_left₀ (by norm_num) hB 5
    linarith [show (396 : ℝ) ≤ 100 ^ 5 by norm_num]
  constructor
  · rw [hδ, inv_eq_one_div, div_le_div_iff₀ hh0 (pow_pos hB0 _), one_mul]
    refine le_trans ?_ hh
    have h1 : B ^ 29 * B ^ 21 * 1 ≤ B ^ 29 * B ^ 21 * t := mul_le_mul_of_nonneg_left ht (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h29 (show 0 ≤ B ^ 21 by positivity)
    linear_combination h1 + h2
  · have he0 : 0 ≤ e := by rw [he]; positivity
    have h1 : h * e ≤ 2 * (B ^ 50 * t)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right hh' he0).trans (le_of_eq ?_)
      rw [he]
      field_simp
    have h2 : h * δ ^ 2 ≤ 196 * B ^ 2 * (B ^ 50 * t)⁻¹ := by
      have e1 : h * δ ^ 2 = 196 * B ^ 2 * h⁻¹ := by
        rw [hδ]
        field_simp
        ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hh) (by positivity)
    have e2 : B * (2 * h * (B ^ 42 * (e + δ ^ 2))) = 2 * B ^ 43 * (h * e + h * δ ^ 2) := by ring
    rw [e2]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans ?_
    have e3 : 2 * B ^ 43 * (2 * (B ^ 50 * t)⁻¹ + 196 * B ^ 2 * (B ^ 50 * t)⁻¹) =
        (4 + 392 * B ^ 2) / B ^ 7 * t⁻¹ := by
      field_simp
      ring
    rw [e3]
    refine mul_le_of_le_one_left (inv_nonneg.2 ht0.le) ?_
    rw [div_le_one (pow_pos hB0 _)]
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ B ^ 2 by positivity)
    have h7 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ (by linarith)
    linear_combination h6 + 4 * h7

end QD.M9Locality
