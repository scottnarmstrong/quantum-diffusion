module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QD.Defs.Setting.Lengths

/-!
# The sizes used in Lemma 14.16 for large `J_-`

Elementary bounds in `J_-` (with `J = J_-^B` and `n = ⌈J^{80}⌉`), each true once `J_-` is large.
-/

@[expose] public section

open Filter Topology

namespace QD.M9Corrected

/-- `c x^q ≤ x^p` for large `x`, when `q < p`. -/
lemma ev_mul_rpow_le {q p : ℝ} (hqp : q < p) (c : ℝ) : ∀ᶠ x : ℝ in atTop, c * x ^ q ≤ x ^ p := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hqp)).eventually_ge_atTop c, eventually_gt_atTop 0] with x hx hx0
  have e : x ^ p = x ^ (p - q) * x ^ q := by rw [← Real.rpow_add hx0, sub_add_cancel]
  rw [e]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)

/-- `a + b log x ≤ x^ν` for large `x`, when `ν > 0`. -/
lemma ev_log_le {ν : ℝ} (hν : 0 < ν) (a b : ℝ) : ∀ᶠ x : ℝ in atTop, a + b * Real.log x ≤ x ^ ν := by
  have h1 : ∀ᶠ x : ℝ in atTop, (|b| + 1) * Real.log x ≤ x ^ ν / 2 := by
    filter_upwards [((isLittleO_log_rpow_atTop hν).const_mul_left (2 * (|b| + 1))).bound one_pos,
      eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), norm_mul, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg (by positivity)] at hx
    linarith
  have h2 : ∀ᶠ x : ℝ in atTop, 2 * |a| ≤ x ^ ν := (tendsto_rpow_atTop hν).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with x h1 h2 hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h3 : b * Real.log x ≤ (|b| + 1) * Real.log x :=
    mul_le_mul_of_nonneg_right ((le_abs_self b).trans (by linarith)) hl
  have h4 := le_abs_self a
  linarith

/-- The side `n = ⌈J^{80}⌉` of the subcube. -/
lemma side_facts {Jm B : ℝ} (h2 : 2 ≤ Jm) (hB : 1000 ≤ B) :
    Jm ^ (40 : ℝ) ≤ Jm ^ B ∧ (Jm ^ B) ^ (80 : ℝ) ≤ (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ∧
      (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ≤ (Jm ^ B) ^ (100 : ℝ) ∧ Jm ^ (90 : ℝ) ≤ (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ∧
      (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ≤ Jm ^ (B ^ 3) ∧ Jm ^ B ≤ (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ∧
      (4 : ℝ) ≤ (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ∧ ((⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) ^ (-2 : ℝ) ≤ Jm ^ (-10 : ℝ) ∧
      Jm ≤ Jm ^ B ∧ Jm ^ (80 * B) = (Jm ^ B) ^ (80 : ℝ) := by
  have hJm0 : 0 < Jm := by linarith
  have hJm1 : 1 ≤ Jm := by linarith
  have hB0 : 0 < B := by linarith
  have hB3 : 100 * B ≤ B ^ 3 := by
    have h1 : (100 : ℝ) ≤ B ^ 2 := by nlinarith
    calc 100 * B ≤ B ^ 2 * B := mul_le_mul_of_nonneg_right h1 hB0.le
      _ = B ^ 3 := by ring
  set J := Jm ^ B with hJ
  set n : ℕ := ⌈J ^ (80 : ℝ)⌉₊ with hn
  have hJ1 : 1 ≤ J := Real.one_le_rpow hJm1 hB0.le
  have hJ0 : 0 < J := by linarith
  have hJmJ : Jm ≤ J := by
    have := Real.rpow_le_rpow_of_exponent_le hJm1 (show (1 : ℝ) ≤ B by linarith)
    rwa [Real.rpow_one] at this
  have hJ80 : J ^ (80 : ℝ) = Jm ^ (80 * B) := by
    rw [hJ, ← Real.rpow_mul hJm0.le, mul_comm]
  have hn1 : J ^ (80 : ℝ) ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) ≤ J ^ (80 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJ80ge : 1 ≤ J ^ (80 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have hJ20 : 2 ≤ J ^ (20 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 20 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hJ100 : J ^ (100 : ℝ) = J ^ (20 : ℝ) * J ^ (80 : ℝ) := by
    rw [← Real.rpow_add hJ0]
    norm_num
  have hn100 : (n : ℝ) ≤ J ^ (100 : ℝ) := by
    rw [hJ100]
    nlinarith
  have hJm90 : Jm ^ (90 : ℝ) ≤ n := by
    refine le_trans ?_ hn1
    rw [hJ80]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith)
  have hnB3 : (n : ℝ) ≤ Jm ^ (B ^ 3) := by
    refine hn100.trans (le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_exponent_le hJm1 hB3))
    rw [hJ, ← Real.rpow_mul hJm0.le, mul_comm]
  have hJ80' : J ≤ J ^ (80 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 80 by norm_num)
    rwa [Real.rpow_one] at this
  have hJm90' : (1 : ℝ) ≤ Jm ^ (90 : ℝ) := Real.one_le_rpow hJm1 (by norm_num)
  have hn4 : (4 : ℝ) ≤ n := by
    have h22 : (2 : ℝ) ≤ J := h2.trans hJmJ
    have h := Real.rpow_le_rpow_of_exponent_le hJ1 (show (2 : ℝ) ≤ 80 by norm_num)
    have e : J ^ (2 : ℝ) = J * J := by rw [Real.rpow_two, sq]
    have h4' : (4 : ℝ) ≤ J * J := by nlinarith
    rw [e] at h
    linarith
  have hn2' : (n : ℝ) ^ (-2 : ℝ) ≤ Jm ^ (-10 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by linarith) hJm90 (by norm_num)).trans ?_
    rw [← Real.rpow_mul hJm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by norm_num)
  exact ⟨Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith), hn1, hn100, hJm90, hnB3, hJ80'.trans hn1, hn4, hn2',
    hJmJ, hJ80.symm⟩

/-- The thresholds `R = J_-^{ν₀/2}`, `R' = J_-^{ν₀}` and the change of time. -/
lemma nu_facts {Jm ν₀ : ℝ} (h2 : 2 ≤ Jm) (hν : 0 < ν₀) (hν' : ν₀ ≤ 1 / 100) (h4 : 2 ≤ Jm ^ (ν₀ / 2))
    (h5 : 2 * Jm ^ ν₀ ≤ Jm ^ (1 / 4 : ℝ)) :
    Jm ^ (-90 : ℝ) ≤ (Jm ^ (ν₀ / 2))⁻¹ - (Jm ^ ν₀)⁻¹ ∧ Jm ^ (-90 : ℝ) ≤ Jm ^ ν₀ - Jm ^ (ν₀ / 2) ∧
      Jm ^ (-(1 / 4 : ℝ)) ≤ (Jm ^ ν₀)⁻¹ / 2 ∧
      Jm ^ (-90 : ℝ) + (Jm ^ (-(1 / 4 : ℝ)) + 2 * Jm ^ (-(1 / 4 : ℝ)) / ((Jm ^ ν₀)⁻¹) ^ 2) ≤ 4 * Jm ^ (-0.1 : ℝ) := by
  have hJm0 : 0 < Jm := by linarith
  have hJm1 : 1 ≤ Jm := by linarith
  have hnu : Jm ^ ν₀ = Jm ^ (ν₀ / 2) * Jm ^ (ν₀ / 2) := by
    rw [← Real.rpow_add hJm0]
    ring_nf
  have hm90nu : Jm ^ (-90 : ℝ) ≤ (Jm ^ ν₀)⁻¹ := by
    rw [← Real.rpow_neg hJm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith)
  have hm1 : Jm ^ (-90 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJm1 (by norm_num)
  have hδ : Jm ^ (-(1 / 4 : ℝ)) ≤ (Jm ^ ν₀)⁻¹ / 2 := by
    have e : (Jm ^ ν₀)⁻¹ / 2 = (2 * Jm ^ ν₀)⁻¹ := by rw [mul_inv, div_eq_mul_inv, mul_comm]
    rw [e, Real.rpow_neg hJm0.le]
    exact inv_anti₀ (by positivity) h5
  have hδ1 : Jm ^ (-(1 / 4 : ℝ)) ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJm1 (by norm_num)
  have h90 : Jm ^ (-90 : ℝ) ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJm1 (by norm_num)
  have hsq : 2 * Jm ^ (-(1 / 4 : ℝ)) / ((Jm ^ ν₀)⁻¹) ^ 2 ≤ 2 * Jm ^ (-0.1 : ℝ) := by
    rw [inv_pow, div_inv_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJm0.le, ← Real.rpow_add hJm0]
    exact Real.rpow_le_rpow_of_exponent_le hJm1 (by push_cast; linarith)
  set t := Jm ^ (ν₀ / 2) with ht
  have ht0 : 0 < t := by linarith
  refine ⟨?_, ?_, hδ, by linarith⟩
  · rw [hnu] at hm90nu ⊢
    have : (t * t)⁻¹ ≤ t⁻¹ - (t * t)⁻¹ := by
      rw [mul_inv, ← sub_nonneg]
      have e : t⁻¹ - t⁻¹ * t⁻¹ - t⁻¹ * t⁻¹ = t⁻¹ * t⁻¹ * (t - 2) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  · rw [hnu]
    nlinarith

/-- The cell lengths `ℓ_y = ⌈y^{0.6}⌉`. -/
lemma ell_facts {y : ℝ} (hy : 1 ≤ y) (hy4 : 2 ≤ y ^ (0.4 : ℝ)) :
    (ellOf y : ℝ) ≤ 2 * y ^ (0.6 : ℝ) ∧ 2 * y ^ (0.6 : ℝ) ≤ y ∧ 0 < ellOf y ∧ 3 * ellOf y / y ≤ 6 * y ^ (-0.4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have h1 : 1 ≤ y ^ (0.6 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hc : (ellOf y : ℝ) ≤ y ^ (0.6 : ℝ) + 1 := by
    rw [ellOf, Numbers.cellExp]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpos : 0 < ellOf y := by
    rw [ellOf, Nat.ceil_pos]
    positivity
  have e : y = y ^ (0.4 : ℝ) * y ^ (0.6 : ℝ) := by
    rw [← Real.rpow_add hy0]
    norm_num
  have h2 : 2 * y ^ (0.6 : ℝ) ≤ y := by
    nth_rewrite 2 [e]
    exact mul_le_mul_of_nonneg_right hy4 (by positivity)
  refine ⟨by linarith, h2, hpos, ?_⟩
  rw [div_le_iff₀ hy0]
  have e2 : y ^ (-0.4 : ℝ) * y = y ^ (0.6 : ℝ) := by
    rw [← Real.rpow_add_one hy0.ne']
    norm_num
  rw [mul_assoc, e2]
  linarith

/-- `2 e^{-x^{0.00003}} ≤ e^{-x^{0.00002}}` from `log 2 + x^{0.00002} ≤ x^{0.00003}`. -/
lemma exp_two_le {x : ℝ} (h1 : 2 * x ^ (0.00002 : ℝ) ≤ x ^ (0.00003 : ℝ)) (h2 : Real.log 2 ≤ x ^ (0.00002 : ℝ)) :
    2 * Real.exp (-(x ^ (0.00003 : ℝ))) ≤ Real.exp (-(x ^ (0.00002 : ℝ))) := by
  have h3 : Real.exp (-(x ^ (0.00003 : ℝ))) ≤ Real.exp (-(x ^ (0.00002 : ℝ)) - Real.log 2) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_sub, Real.exp_log (by norm_num)] at h3
  linarith

/-- The logarithm of the side. -/
lemma log_side {Jm B ν₀ : ℝ} (h2 : 2 ≤ Jm) (hB : 1000 ≤ B) (h11 : Real.log 3 + 80 * B * Real.log Jm ≤ Jm ^ ν₀)
    (M : ℕ) (hM : (M : ℝ) ≤ Jm ^ ν₀) (hνB : Jm ^ ν₀ ≤ Jm ^ (80 * B)) :
    Real.log ((⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℕ) + M) ≤ Jm ^ ν₀ := by
  obtain ⟨-, hn1, -, -, -, -, -, -, -, hJ80⟩ := side_facts h2 hB
  have hJm0 : 0 < Jm := by linarith
  have hn2 : (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) ≤ (Jm ^ B) ^ (80 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJ1 : 1 ≤ (Jm ^ B) ^ (80 : ℝ) := by
    rw [← hJ80]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hMJ : (M : ℝ) ≤ (Jm ^ B) ^ (80 : ℝ) := by rw [← hJ80]; linarith
  have hsum : ((⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) + M ≤ 3 * (Jm ^ B) ^ (80 : ℝ) := by linarith
  have hpos : 0 < ((⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℕ) : ℝ) + M := by
    have : (0 : ℝ) < (⌈(Jm ^ B) ^ (80 : ℝ)⌉₊ : ℝ) := by linarith
    positivity
  refine (Real.log_le_log hpos hsum).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), ← hJ80, Real.log_rpow hJm0]
  exact h11

end QD.M9Corrected
