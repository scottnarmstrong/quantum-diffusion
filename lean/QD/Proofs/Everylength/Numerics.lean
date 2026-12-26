module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The conditions "for large `M`" of Proposition 12.4 and the failure probabilities

Paper: ("less than `(n+M)^{-D-3}` for large `M` by the restriction on `log(n+1)` ... since
`b > 10^3/ν₀`").
-/

public section

open Filter

namespace QD.Everylength

lemma eventually_le_rpow (K : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ M : ℕ in atTop, K ≤ (M : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K

lemma eventually_mul_rpow_le (K : ℝ) {α β : ℝ} (h : β < α) :
    ∀ᶠ M : ℕ in atTop, K * (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (-β) := by
  filter_upwards [eventually_le_rpow K (sub_pos.2 h), eventually_ge_atTop 1] with M hK hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  refine (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hM0.le _)).trans_eq ?_
  rw [← Real.rpow_add hM0]
  ring_nf

lemma eventually_rpow_le (α : ℝ) (hα : 0 < α) {c : ℝ} (hc : 0 < c) : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-α) ≤ c := by
  filter_upwards [eventually_mul_rpow_le c⁻¹ hα] with M h
  rw [neg_zero, Real.rpow_zero] at h
  have := mul_le_mul_of_nonneg_left h hc.le
  rwa [mul_inv_cancel_left₀ hc.ne', mul_one] at this

lemma eventually_log (K L : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ M : ℕ in atTop, L + K * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ M := by
  filter_upwards [eventually_le_rpow (3 * K + |L|) (show (0 : ℝ) < 0.05 by norm_num), eventually_ge_atTop 1]
    with M h hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hM0 : (0 : ℝ) < M := one_pos.trans_le hM1
  have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (0.95 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hlog : Real.log M ≤ 2 * (M : ℝ) ^ (0.95 : ℝ) := by
    have h2 := Real.log_le_rpow_div hM0.le (show (0 : ℝ) < 0.5 by norm_num)
    have h3 : (M : ℝ) ^ (0.5 : ℝ) ≤ (M : ℝ) ^ (0.95 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    refine h2.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hL : L ≤ |L| * (M : ℝ) ^ (0.95 : ℝ) := (le_abs_self L).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  have hsum : K * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ 3 * K * (M : ℝ) ^ (0.95 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hK).trans_eq ?_
    ring
  have hprod : (3 * K + |L|) * (M : ℝ) ^ (0.95 : ℝ) ≤ M := by
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans h1)).trans_eq ?_
    rw [← Real.rpow_add hM0]
    norm_num
  linarith [add_mul (3 * K) |L| ((M : ℝ) ^ (0.95 : ℝ))]

/-- The numerical conditions on `M`. -/
structure Large (M : ℕ) (bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ d e Cg c₀ Cm CN : ℝ) : Prop where
  M5 : 5 ≤ M
  L2 : 2 ≤ (M : ℝ) ^ bexp
  Cq2 : Cq ≤ ((M : ℝ) ^ bexp) ^ (ν₀ / 2)
  C2 : C₂ ≤ ((M : ℝ) ^ bexp) ^ ν₀
  big1 : 2 * c₁⁻¹ ≤ ((M : ℝ) ^ bexp) ^ ν₀
  big2 : C₁ + 1 ≤ ((M : ℝ) ^ bexp) ^ ν₀
  bigK : 27 * K ≤ ((M : ℝ) ^ bexp) ^ ν₀
  err1 : Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ (M : ℝ) ^ (-0.48 : ℝ)
  err2 : 54 * (Cpr * q) ^ 2 * Cq * (M : ℝ) ^ (-0.5 : ℝ) ≤ (M : ℝ) ^ (-0.48 : ℝ)
  err4 : (M : ℝ) ^ (-0.47 : ℝ) ≤ 1 / 6
  init : (M : ℝ) ^ (-0.48 : ℝ) ≤ μ₀
  dlt : (M : ℝ) ^ (-0.48 : ℝ) ≤ d
  half : (M : ℝ) ^ (-0.5 : ℝ) ≤ c₁ / 2
  l1 : (Cq + 1) * (M : ℝ) ^ (-0.5 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ)
  l2 : (Cdist + C) * (M : ℝ) ^ (-0.48 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ)
  l3 : (1 + C) * (M : ℝ) ^ (-0.49 : ℝ) ≤ (M : ℝ) ^ (-0.475 : ℝ)
  g1 : (M : ℝ) ^ (-0.475 : ℝ) ≤ e
  g2 : (1 + 8 * Cm * Cg * c₀) * (M : ℝ) ^ (-0.475 : ℝ) ≤ (M : ℝ) ^ (-0.47 : ℝ)
  p1 : (D + 1) * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ M
  p2 : Real.log CN + (D + 4) * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ M

lemma eventually_large {bexp ν₀ D c₁ μ₀ d e : ℝ} (Cpr q Cq C₂ C₁ K Cdist C Cg c₀ Cm CN : ℝ) (hb : 0 < bexp)
    (hν : 0 < ν₀) (hD : 0 < D) (hc₁ : 0 < c₁) (hμ : 0 < μ₀) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ M : ℕ in atTop, Large M bexp ν₀ Cpr q D Cq C₂ c₁ C₁ K Cdist C μ₀ d e Cg c₀ Cm CN := by
  have hpow : ∀ X : ℝ, ∀ {ν : ℝ}, 0 < ν → ∀ᶠ M : ℕ in atTop, X ≤ ((M : ℝ) ^ bexp) ^ ν := by
    intro X ν hν
    filter_upwards [eventually_le_rpow X (mul_pos hb hν)] with M h
    rwa [← Real.rpow_mul (Nat.cast_nonneg _)]
  filter_upwards [eventually_ge_atTop 5, eventually_le_rpow 2 hb, hpow Cq (half_pos hν), hpow C₂ hν,
    hpow (2 * c₁⁻¹) hν, hpow (C₁ + 1) hν, hpow (27 * K) hν,
    eventually_mul_rpow_le Cq (show (0.48 : ℝ) < 0.5 by norm_num),
    eventually_mul_rpow_le (54 * (Cpr * q) ^ 2 * Cq) (show (0.48 : ℝ) < 0.5 by norm_num),
    eventually_rpow_le 0.47 (by norm_num) (show (0 : ℝ) < 1 / 6 by norm_num),
    eventually_rpow_le 0.48 (by norm_num) hμ, eventually_rpow_le 0.48 (by norm_num) hd,
    eventually_rpow_le 0.5 (by norm_num) (half_pos hc₁),
    eventually_mul_rpow_le (Cq + 1) (show (0.475 : ℝ) < 0.5 by norm_num),
    eventually_mul_rpow_le (Cdist + C) (show (0.475 : ℝ) < 0.48 by norm_num),
    eventually_mul_rpow_le (1 + C) (show (0.475 : ℝ) < 0.49 by norm_num),
    eventually_rpow_le 0.475 (by norm_num) he,
    eventually_mul_rpow_le (1 + 8 * Cm * Cg * c₀) (show (0.47 : ℝ) < 0.475 by norm_num),
    eventually_log (D + 1) 0 (by linarith), eventually_log (D + 4) (Real.log CN) (by linarith)]
    with M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  rw [zero_add] at h19
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

lemma log_add_le {n M : ℕ} (hM : 1 ≤ M) (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ)) :
    Real.log ((n : ℝ) + M) ≤ (M : ℝ) ^ (0.95 : ℝ) + Real.log M := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h : (n : ℝ) + M ≤ (n + 1) * M := by nlinarith
  refine (Real.log_le_log (by linarith) h).trans ?_
  rw [Real.log_mul (by linarith) (by linarith)]
  linarith

/-- The failure probability of the continuation. -/
lemma exp_le_rpow {n M : ℕ} {D L : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ))
    (h : (D + 1) * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ M) (hL : (M : ℝ) ≤ L) :
    Real.exp (-L) ≤ ((n : ℝ) + M) ^ (-(D + 1)) := by
  have h0 : (0 : ℝ) < (n : ℝ) + M :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.2 hM)
  rw [Real.rpow_def_of_pos h0, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (log_add_le hM hn) (show (0 : ℝ) ≤ D + 1 by linarith)
  linarith

/-- The failure probability of the bound on the norm of the input. -/
lemma nets_le_rpow {n M : ℕ} {D CN cN K : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D) (hn1 : 1 ≤ n) (hCN : 0 < CN)
    (hK : cN * K ^ 2 = CN + 1) (hn : Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ))
    (h : Real.log CN + (D + 4) * ((M : ℝ) ^ (0.95 : ℝ) + Real.log M) ≤ M) :
    CN * (n : ℝ) ^ 3 * Real.exp (CN * M - cN * M * K ^ 2) ≤ ((n : ℝ) + M) ^ (-(D + 1)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have h0 : (0 : ℝ) < (n : ℝ) + M := add_pos hn0 (Nat.cast_pos.2 hM)
  have e : CN * M - cN * M * K ^ 2 = -(M : ℝ) := by
    linear_combination (-(M : ℝ)) * hK
  have h3 : (n : ℝ) ^ 3 = Real.exp (3 * Real.log n) := by
    rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
  have h4 : CN * (n : ℝ) ^ 3 * Real.exp (CN * M - cN * M * K ^ 2) =
      Real.exp (Real.log CN + 3 * Real.log n - M) := by
    rw [e, h3, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hCN]
  rw [h4, Real.rpow_def_of_pos h0, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (log_add_le hM hn) (show (0 : ℝ) ≤ D + 4 by linarith)
  have h2 : Real.log n ≤ Real.log ((n : ℝ) + M) :=
    Real.log_le_log hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
  linarith

lemma four_mul_rpow_le {x D : ℝ} (hx : 4 ≤ x) : 4 * x ^ (-(D + 1)) ≤ x ^ (-D) := by
  have hx0 : 0 < x := by linarith
  have e : x ^ (-D) = x * x ^ (-(D + 1)) := by
    rw [neg_add, Real.rpow_add hx0, Real.rpow_neg_one, mul_left_comm, mul_inv_cancel₀ hx0.ne', mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)

end QD.Everylength
