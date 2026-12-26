module

public import QD.Lib.RpowEventually

/-!
# Lemma 19.9: the conditions "for large `J`"
-/

public section

open Filter

namespace QD.M14Transfer

/-- The inequalities between powers of `J` used on the good event: `N` bounds the number of sites of the fixed support, `J^νe`
the blocks, `J^κ` the inverse of the ball matrix at `s_J`, `c₀` is the lower bound of `Im msc`. -/
structure Large (N νe ν₀ ν₅ κ c₀ J : ℝ) : Prop where
  one : 1 ≤ J
  small : N ^ 2 * (J ^ νe / J) ≤ 1
  inverse : J ^ κ * (N ^ 2 * (J ^ νe / J)) ≤ 1 / 2
  singular : N ^ 2 * (J ^ νe / J) ≤ J ^ (-ν₅) / 2
  sum : N ^ 2 * J ^ νe + 3 + 2 * J ^ κ + N ^ 2 * (1 + 2 * J ^ νe) + N ^ 2 * J ^ (ν₀ / 2) ≤ J ^ (1 / 100 : ℝ)
  first : J ^ (-100 : ℝ) * (N ^ 2 * (1 + 2 * J ^ νe)) ^ 2 ≤ J ^ (-κ) / 2
  lower : J ^ (-(1 / 100 : ℝ)) ≤ J ^ (-κ) / (2 * (32 / c₀ ^ 2 * J ^ (3 * ν₀ / 2))) -
    N ^ 2 * J ^ (ν₀ / 2) * (3 * (N ^ 2 * (1 + 2 * J ^ νe)) * (N ^ 2 * (J ^ νe / J)))

lemma eventually_large {N νe ν₀ ν₅ κ c₀ : ℝ} (hN : 1 ≤ N) (hνe : 0 ≤ νe) (hνe1 : νe ≤ 1 / 1000) (_hν₀ : 0 ≤ ν₀)
    (hν₀1 : ν₀ ≤ 1 / 1000) (hν₅1 : ν₅ ≤ 1 / 1000) (_hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 1000) (hc : 0 < c₀) :
    ∀ᶠ J : ℝ in atTop, Large N νe ν₀ ν₅ κ c₀ J := by
  set C₁ : ℝ := 2 * (32 / c₀ ^ 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (N ^ 2)
      (a := νe - 1) (b := 0) (by linarith) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (2 * N ^ 2)
      (a := κ + νe - 1) (b := 0) (by linarith) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (2 * N ^ 2)
      (a := νe - 1 + ν₅) (b := 0) (by linarith) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (7 * N ^ 2 + 5)
      (a := 1 / 1000) (b := 1 / 100) (by norm_num) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (18 * N ^ 4)
      (a := -100 + 2 * νe + κ) (b := 0) (by linarith) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (2 * C₁)
      (a := -(1 / 100)) (b := -(κ + 3 * ν₀ / 2)) (by linarith) one_pos,
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow (2 * C₁ * (9 * N ^ 6))
      (a := ν₀ / 2 + 2 * νe - 1) (b := -(κ + 3 * ν₀ / 2)) (by linarith) one_pos]
    with J h1 h2 h3 h4 h5 h6 h7 h8
  rw [one_mul] at h2 h3 h4 h5 h6 h7 h8
  replace h2 := h2.le
  replace h3 := h3.le
  replace h4 := h4.le
  replace h5 := h5.le
  replace h6 := h6.le
  replace h7 := h7.le
  replace h8 := h8.le
  have hJ : 0 < J := one_pos.trans_le h1
  rw [Real.rpow_zero] at h2 h3 h4 h6
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hdiv : J ^ νe / J = J ^ (νe - 1) := by rw [Real.rpow_sub hJ, Real.rpow_one]
  have hβ1 : 1 ≤ J ^ νe := Real.one_le_rpow h1 hνe
  have mono : ∀ {a : ℝ}, a ≤ 1 / 1000 → J ^ a ≤ J ^ (1 / 1000 : ℝ) := fun h => Real.rpow_le_rpow_of_exponent_le h1 h
  have hsmall : N ^ 2 * (J ^ νe / J) ≤ 1 := by rwa [hdiv]
  refine ⟨h1, hsmall, ?_, ?_, ?_, ?_, ?_⟩
  · have e : J ^ κ * (N ^ 2 * (J ^ νe / J)) = N ^ 2 * J ^ (κ + νe - 1) := by
      rw [hdiv, add_sub_assoc, Real.rpow_add hJ]
      ring
    rw [e]
    linarith
  · have e : J ^ (νe - 1 + ν₅) = J ^ (νe - 1) * J ^ ν₅ := Real.rpow_add hJ _ _
    rw [hdiv, Real.rpow_neg hJ.le, inv_eq_one_div, div_div, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hJ _) two_pos)]
    rw [e] at h4
    linear_combination h4
  · have a1 := mono hνe1
    have a2 := mono hκ1
    have a3 := mono (show ν₀ / 2 ≤ 1 / 1000 by linarith)
    have a0 : 1 ≤ J ^ (1 / 1000 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have b1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg N)
    have b3 := mul_le_mul_of_nonneg_left a3 (sq_nonneg N)
    have b0 := mul_le_mul_of_nonneg_left a0 (sq_nonneg N)
    linarith
  · have hρ : (N ^ 2 * (1 + 2 * J ^ νe)) ^ 2 ≤ 9 * N ^ 4 * J ^ (2 * νe) := by
      have h9 : N ^ 2 * (1 + 2 * J ^ νe) ≤ 3 * N ^ 2 * J ^ νe := by
        have := mul_le_mul_of_nonneg_left (show 1 + 2 * J ^ νe ≤ 3 * J ^ νe by linarith) (sq_nonneg N)
        linarith
      refine (pow_le_pow_left₀ (by positivity) h9 2).trans_eq ?_
      rw [two_mul νe, Real.rpow_add hJ]
      ring
    have e : J ^ (-100 + 2 * νe + κ) = J ^ (-100 : ℝ) * J ^ (2 * νe) * J ^ κ := by
      rw [Real.rpow_add hJ, Real.rpow_add hJ]
    rw [e] at h6
    refine (mul_le_mul_of_nonneg_left hρ (Real.rpow_nonneg hJ.le _)).trans ?_
    rw [Real.rpow_neg hJ.le κ, inv_eq_one_div, div_div, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hJ _) two_pos)]
    linear_combination h6
  · set T : ℝ := J ^ (-(κ + 3 * ν₀ / 2)) / C₁ with hT
    have hmain : J ^ (-κ) / (2 * (32 / c₀ ^ 2 * J ^ (3 * ν₀ / 2))) = T := by
      rw [hT, hC₁, neg_add, Real.rpow_add hJ, Real.rpow_neg hJ.le (3 * ν₀ / 2)]
      field_simp
    have hA : J ^ (-(1 / 100 : ℝ)) ≤ T / 2 := by
      rw [hT, div_div, le_div_iff₀ (mul_pos hC₁0 two_pos)]
      linear_combination h7
    have hB : N ^ 2 * J ^ (ν₀ / 2) * (3 * (N ^ 2 * (1 + 2 * J ^ νe)) * (N ^ 2 * (J ^ νe / J))) ≤ T / 2 := by
      have h9 : N ^ 2 * (1 + 2 * J ^ νe) ≤ 3 * N ^ 2 * J ^ νe := by
        have := mul_le_mul_of_nonneg_left (show 1 + 2 * J ^ νe ≤ 3 * J ^ νe by linarith) (sq_nonneg N)
        linarith
      have h10 : N ^ 2 * J ^ (ν₀ / 2) * (3 * (N ^ 2 * (1 + 2 * J ^ νe)) * (N ^ 2 * (J ^ νe / J))) ≤
          9 * N ^ 6 * J ^ (ν₀ / 2 + 2 * νe - 1) := by
        have e : J ^ (ν₀ / 2 + 2 * νe - 1) = J ^ (ν₀ / 2) * J ^ νe * J ^ (νe - 1) := by
          rw [← Real.rpow_add hJ, ← Real.rpow_add hJ]
          ring_nf
        rw [e, hdiv]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by norm_num))
          (mul_nonneg (sq_nonneg N) (Real.rpow_nonneg hJ.le _)))
          (mul_nonneg (sq_nonneg N) (Real.rpow_nonneg hJ.le _))).trans_eq ?_
        ring
      refine h10.trans ?_
      rw [hT, div_div, le_div_iff₀ (mul_pos hC₁0 two_pos)]
      linear_combination h8
    rw [hmain]
    linarith

end QD.M14Transfer
