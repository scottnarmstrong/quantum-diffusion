module

public import QD.Lib.M9FullCore.Prob
public import QD.Lib.RpowEventually

/-!
# Lemma 14.20: the small terms of Step 2 on the full cube

The errors of the tiling in `full_asm` (far kernel entries `C e^{-c'J^{γ}}`, tails
`n^{-N_b}`, agreement rows `C_N n^{-N'}`, kernel locality `2s^L/(1-s)` with `L ≥ J³`, displacement weight at most `n^{200}`)
are negligible: `full_small` bounds their weighted sum by any `e > 0` for large `J`, uniformly in `J^{90} ≤ n ≤ J^{B'}`, once
`N_b, N' ≥ 300`. `tau_e_le`, `h_d_le`: the two explicit hypotheses `hτe`, `hdC` of `full_asm` reduce to it.
-/

@[expose] public section

open Filter

namespace QD.Lib.M9FullCore

lemma rpow_le_of_ge {J n a : ℝ} (hJ : 1 ≤ J) (hn : J ^ (90 : ℝ) ≤ n) (ha : a ≤ 0) : n ^ a ≤ J ^ (90 * a) := by
  have hJ0 : 0 < J := by linarith
  rw [Real.rpow_mul hJ0.le]
  exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hJ0 _) hn ha

lemma pow_le_of_le {J n B' : ℝ} (hJ : 1 ≤ J) (hn0 : 0 ≤ n) (hn : n ≤ J ^ B') (k : ℕ) : n ^ k ≤ J ^ (B' * k) := by
  have hJ0 : 0 < J := by linarith
  rw [Real.rpow_mul hJ0.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ hn0 hn k

lemma one_sub_pow_le {J : ℝ} (hJ : 1 ≤ J) {L : ℕ} (hL : J ^ (3 : ℕ) ≤ L) :
    (1 - J ^ (-2 : ℝ)) ^ L ≤ Real.exp (-J) := by
  have hJ0 : 0 < J := by linarith
  have hx : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hx0 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  calc (1 - J ^ (-2 : ℝ)) ^ L ≤ Real.exp (-J ^ (-2 : ℝ)) ^ L :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-J ^ (-2 : ℝ))]) L
    _ = Real.exp (-(J ^ (-2 : ℝ) * L)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-J) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have h2 : J ^ (-2 : ℝ) * J ^ (3 : ℕ) = J := by
          rw [Real.rpow_neg hJ0.le, Real.rpow_two]
          field_simp
        calc J = J ^ (-2 : ℝ) * J ^ (3 : ℕ) := h2.symm
          _ ≤ J ^ (-2 : ℝ) * L := mul_le_mul_of_nonneg_left hL hx0.le

/-- **The small terms of Step 2.** -/
lemma full_small {B' γ Ck c' CN Nb N' e : ℝ} (hγ : 0 < γ) (hCk : 0 ≤ Ck) (hc' : 0 < c') (hCN : 0 ≤ CN)
    (hNb : 300 ≤ Nb) (hN' : 300 ≤ N') (he : 0 < e) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℝ, J ^ (90 : ℝ) ≤ n → n ≤ J ^ B' → ∀ L : ℕ, J ^ (3 : ℕ) ≤ L →
      n ^ (200 : ℕ) * ((J ^ (10 : ℝ) * n ^ (-Nb) + n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ)))) +
        n ^ 3 * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')) + 2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) +
        (J ^ (10 : ℝ) * (n ^ (-Nb) + n ^ 3 * (CN * n ^ (-N'))) + n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ))))) ≤ e := by
  have e8 : 0 < e / 8 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt 1 (by norm_num : (10 : ℝ) - 9000 < 0) e8,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt (CN * (3 + CN)) (by norm_num : (10 : ℝ) - 8730 < 0) e8,
    eventually_rpow_mul_exp_neg_le (B' * 203) hγ hc' (show 0 < e / 8 / (Ck + 1) by positivity),
    eventually_rpow_mul_exp_neg_le (B' * 203 + 2) one_pos one_pos (show 0 < e / 16 by positivity)]
    with J hJ h1 h3 h2 h4 n hn1 hn2 L hL
  have hJ0 : 0 < J := by linarith
  have hJn : 1 ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hn : 1 ≤ n := hJn.trans hn1
  have hn0 : 0 < n := by linarith
  have hJ10 : 1 ≤ J ^ (10 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  -- the powers of `n`
  have hb : n ^ (200 : ℕ) * n ^ (-Nb) ≤ J ^ (90 * (200 - Nb)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    exact (rpow_le_of_ge hJ hn1 (by push_cast; linarith)).trans (le_of_eq (by push_cast; ring_nf))
  have hb' : J ^ (90 * (200 - Nb)) ≤ J ^ (-9000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have hN : n ^ (200 : ℕ) * n ^ 3 * n ^ (-N') ≤ J ^ (-8730 : ℝ) := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    refine (rpow_le_of_ge hJ hn1 (by push_cast; linarith)).trans (Real.rpow_le_rpow_of_exponent_le hJ ?_)
    push_cast; linarith
  have hnN : n ^ (-N') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hnN0 : 0 ≤ n ^ (-N') := Real.rpow_nonneg hn0.le _
  have hnb0 : 0 ≤ n ^ (-Nb) := Real.rpow_nonneg hn0.le _
  have h203 : n ^ (200 : ℕ) * n ^ 3 ≤ J ^ (B' * 203) := by
    rw [← pow_add]
    exact (pow_le_of_le hJ hn0.le hn2 203).trans (le_of_eq (by norm_num))
  have hexp0 : 0 ≤ Ck * Real.exp (-(c' * J ^ γ)) := by positivity
  -- the four groups
  have g1 : n ^ (200 : ℕ) * (J ^ (10 : ℝ) * n ^ (-Nb)) ≤ e / 8 := by
    have : J ^ (10 : ℝ) * J ^ (-9000 : ℝ) = 1 * J ^ ((10 : ℝ) - 9000) := by
      rw [one_mul, ← Real.rpow_add hJ0]; ring_nf
    calc n ^ (200 : ℕ) * (J ^ (10 : ℝ) * n ^ (-Nb)) = J ^ (10 : ℝ) * (n ^ (200 : ℕ) * n ^ (-Nb)) := by ring
      _ ≤ J ^ (10 : ℝ) * J ^ (-9000 : ℝ) := mul_le_mul_of_nonneg_left (hb.trans hb') (by positivity)
      _ ≤ e / 8 := by rw [this]; exact h1.le
  have g2 : n ^ (200 : ℕ) * (n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ)))) ≤ e / 8 := by
    have hk : J ^ (B' * 203) * Real.exp (-(c' * J ^ γ)) ≤ e / 8 / (Ck + 1) := h2
    have hk0 : 0 ≤ J ^ (B' * 203) * Real.exp (-(c' * J ^ γ)) := by positivity
    calc n ^ (200 : ℕ) * (n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ))))
        = Ck * (n ^ (200 : ℕ) * n ^ 3 * Real.exp (-(c' * J ^ γ))) := by ring
      _ ≤ (Ck + 1) * (J ^ (B' * 203) * Real.exp (-(c' * J ^ γ))) := by
          gcongr
          · linarith
      _ ≤ (Ck + 1) * (e / 8 / (Ck + 1)) := by gcongr
      _ = e / 8 := by field_simp
  have g3 : n ^ (200 : ℕ) * (n ^ 3 * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))) +
      n ^ (200 : ℕ) * (J ^ (10 : ℝ) * (n ^ 3 * (CN * n ^ (-N')))) ≤ e / 8 := by
    have hx : 0 ≤ n ^ (200 : ℕ) * n ^ 3 * n ^ (-N') := by positivity
    calc _ = (n ^ (200 : ℕ) * n ^ 3 * n ^ (-N')) * (CN * (3 * J ^ (10 : ℝ) + CN * n ^ (-N'))) := by ring
      _ ≤ J ^ (-8730 : ℝ) * (CN * (3 * J ^ (10 : ℝ) + CN * J ^ (10 : ℝ))) := by
          gcongr
          nlinarith
      _ = CN * (3 + CN) * J ^ ((10 : ℝ) - 8730) := by
          rw [show (10 : ℝ) - 8730 = 10 + (-8730) by norm_num, Real.rpow_add hJ0]; ring
      _ ≤ e / 8 := h3.le
  have g4 : n ^ (200 : ℕ) * (n ^ 3 * (2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ)))) ≤ e / 8 := by
    have hq : (1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ) ≤ J ^ (2 : ℝ) * Real.exp (-J) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hJ0.le, neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left (one_sub_pow_le hJ hL) (by positivity)
    have hq0 : 0 ≤ (1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ) := by
      have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
      have : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
      positivity
    have h4' : J ^ (B' * 203) * J ^ (2 : ℝ) * Real.exp (-J) ≤ e / 16 := by
      rw [← Real.rpow_add hJ0]
      simpa only [Real.rpow_one, one_mul] using h4
    calc n ^ (200 : ℕ) * (n ^ 3 * (2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))))
        = 2 * ((n ^ (200 : ℕ) * n ^ 3) * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ))) := by ring
      _ ≤ 2 * (J ^ (B' * 203) * (J ^ (2 : ℝ) * Real.exp (-J))) := by gcongr
      _ ≤ e / 8 := by nlinarith
  calc _ = n ^ (200 : ℕ) * (J ^ (10 : ℝ) * n ^ (-Nb)) + n ^ (200 : ℕ) * (n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ)))) +
        (n ^ (200 : ℕ) * (n ^ 3 * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))) +
          n ^ (200 : ℕ) * (J ^ (10 : ℝ) * (n ^ 3 * (CN * n ^ (-N'))))) +
        n ^ (200 : ℕ) * (n ^ 3 * (2 * ((1 - J ^ (-2 : ℝ)) ^ L / J ^ (-2 : ℝ)))) +
        n ^ (200 : ℕ) * (J ^ (10 : ℝ) * n ^ (-Nb)) + n ^ (200 : ℕ) * (n ^ 3 * (Ck * Real.exp (-(c' * J ^ γ)))) := by ring
    _ ≤ e := by linarith

lemma sqrt27_le : √27 ≤ 6 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- The hypothesis `hτe` of `full_asm` from the smallness of the remaining terms. -/
lemma tau_e_le {τ ε₃ X Y Z : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    τ * (√27 * ((ε₃ / τ + X) + Y) + Z) ≤ √27 * ε₃ + 6 * (X + Y + Z) := by
  have h6 := sqrt27_le
  have h0 : 0 ≤ √27 := Real.sqrt_nonneg _
  have e : τ * (√27 * ((ε₃ / τ + X) + Y) + Z) = √27 * ε₃ + τ * (√27 * (X + Y) + Z) := by
    field_simp
    ring
  rw [e]
  have : τ * (√27 * (X + Y) + Z) ≤ √27 * (X + Y) + Z := by
    have : 0 ≤ √27 * (X + Y) + Z := by positivity
    nlinarith
  nlinarith

/-- The hypothesis `hdC` of `full_asm` from the smallness of the remaining terms. -/
lemma h_d_le {h d₂ W X y Z c : ℝ} (hh : 1 ≤ h) (hW : 0 ≤ W) (hX : 0 ≤ X) (hy : 0 ≤ y) (hZ : 0 ≤ Z) (hc : 0 ≤ c) :
    h ^ (-2 : ℝ) * (√27 * ((h ^ (2 : ℝ) * d₂ + W * X) + c * (W * y)) + W * Z) ≤
      √27 * d₂ + 6 * (W * (X + c * y + Z)) := by
  have h6 := sqrt27_le
  have h0 : 0 ≤ √27 := Real.sqrt_nonneg _
  have hh0 : 0 < h := by linarith
  have e1 : h ^ (-2 : ℝ) * h ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hh0]; norm_num
  have hle : h ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num)
  have hge : 0 ≤ h ^ (-2 : ℝ) := Real.rpow_nonneg hh0.le _
  have e : h ^ (-2 : ℝ) * (√27 * ((h ^ (2 : ℝ) * d₂ + W * X) + c * (W * y)) + W * Z) =
      √27 * d₂ * (h ^ (-2 : ℝ) * h ^ (2 : ℝ)) + h ^ (-2 : ℝ) * (√27 * (W * X + c * (W * y)) + W * Z) := by ring
  rw [e, e1, mul_one]
  have hT : 0 ≤ √27 * (W * X + c * (W * y)) + W * Z := by positivity
  have : h ^ (-2 : ℝ) * (√27 * (W * X + c * (W * y)) + W * Z) ≤ √27 * (W * X + c * (W * y)) + W * Z := by nlinarith
  have hWX : 0 ≤ W * X := by positivity
  have hWy : 0 ≤ c * (W * y) := by positivity
  have hWZ : 0 ≤ W * Z := by positivity
  nlinarith

end QD.Lib.M9FullCore
