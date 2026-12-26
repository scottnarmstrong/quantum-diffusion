module

public import QD.Proofs.M9Full.Num
public import QD.Lib.M9FullCore.FullEv2

/-!
# Lemma 14.20: the conditions on one length

`numJ`: for large `J`, the geometric conditions of the band and agreement steps (the radii `J^{1+γ}`, `⌈J^4⌉`, `⌈J^6⌉`, the
cells `ℓ_J`, the inward subcubes of side `⌈J^{80}⌉`), `C J^{γ₁} ≤ J^{ν₀/2}` and `J^{-2} ≤ ε`; `delta_le`: the truncation error
`(1 + J^{-2})^{-⌈J^4⌉} ≤ J^{-2}` of the Neumann series.
-/

@[expose] public section

open Filter

namespace QD.M9Full

lemma pw {J : ℝ} (hJ : 1 ≤ J) {a b : ℕ} (h : a ≤ b) : J ^ a ≤ J ^ b := pow_le_pow_right₀ hJ h

lemma rpow_le_sq {J a : ℝ} (hJ : 1 ≤ J) (ha : a ≤ 2) : J ^ a ≤ J ^ 2 := by
  have := Real.rpow_le_rpow_of_exponent_le hJ ha
  rwa [Real.rpow_two] at this

lemma ell_le {J : ℝ} (hJ : 1 ≤ J) : (ellOf J : ℝ) ≤ J + 1 := by
  have h1 : (ellOf J : ℝ) < J ^ Numbers.cellExp + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have h2 : J ^ Numbers.cellExp ≤ J := by
    have := Real.rpow_le_rpow_of_exponent_le hJ (show Numbers.cellExp ≤ 1 by unfold Numbers.cellExp; norm_num)
    rwa [Real.rpow_one] at this
  linarith

lemma half_ge' (J : ℝ) : J ^ 80 / 2 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) := by
  have h := QD.Lib.M9FullCore.half_ge J
  have e : J ^ 80 = J ^ (80 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  rw [e]; exact h

/-- The truncation error of the Neumann series at `L ≥ J^4`. -/
lemma delta_le {J : ℝ} (hJ : 1 ≤ J) :
    tauOf J * ((1 / (1 + tauOf J)) ^ ⌈J ^ 4⌉₊ / tauOf J) ≤ J ^ (-2 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  have hτ : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  rw [mul_div_cancel₀ _ hτ.ne', one_div_pow]
  have hL : J ^ 4 ≤ (⌈J ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ tauOf J by linarith) ⌈J ^ 4⌉₊
  have e : J ^ 4 * tauOf J = J ^ 2 := by
    unfold tauOf
    rw [show J ^ 4 = J ^ (4 : ℝ) by rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hJ0,
      show J ^ 2 = J ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    norm_num
  have h2 : J ^ 2 ≤ 1 + ⌈J ^ 4⌉₊ * tauOf J := by nlinarith
  have hJ2 : 0 < J ^ 2 := by positivity
  calc 1 / (1 + tauOf J) ^ ⌈J ^ 4⌉₊ ≤ 1 / J ^ 2 := one_div_le_one_div_of_le hJ2 (h2.trans hb)
    _ = J ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hJ0.le, one_div, show J ^ 2 = J ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]

/-- A power of a large number dominates the previous one. -/
lemma pow_big {J : ℝ} (hJ : 200 ≤ J) (k : ℕ) : 200 * J ^ k ≤ J ^ (k + 1) := by
  rw [pow_succ]; exact mul_le_mul_of_nonneg_left hJ (by positivity) |>.trans_eq' (by ring)

/-- The polynomial conditions for large `J`. -/
lemma poly_facts {K γ J : ℝ} (hK : 0 ≤ K) (hγ : γ ≤ 1) (hJ : 16 * K + 200 ≤ J) :
    2 * (ellOf J : ℝ) ≤ (⌈J ^ 3⌉₊ : ℝ) ∧
      2 * (ellOf J : ℝ) + 1 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) ∧
      8 * J ^ (1.05 : ℝ) ≤ J ^ (90 : ℝ) ∧
      0 < ⌈J ^ 4⌉₊ ∧ 3 * ⌈J ^ 4⌉₊ ≤ ⌈J ^ 6⌉₊ ∧
      2 * J ^ (52 : ℝ) + (⌈J ^ 6⌉₊ : ℝ) + 2 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) ∧
      J ^ 6 ≤ (⌈J ^ 6⌉₊ : ℝ) ∧
      J ^ 6 + 6 * ellOf J + 1 ≤ (((⌈J ^ (80 : ℝ)⌉₊ + 1) / 2 : ℕ) : ℝ) ∧
      (∀ md : ℕ, (md : ℝ) ≤ K * Real.log J + 2 →
        (2 * md + 1) * (J ^ (1 + γ) + 1) + J ^ (1 + γ) ≤ (⌈J ^ 4⌉₊ : ℝ) ∧
        2 * J ^ (1.05 : ℝ) + (3 * ellOf J : ℕ) + ((2 * md + 1) * (J ^ (1 + γ) + 1) + J ^ (1 + γ)) + 1 ≤ J ^ 6 ∧
        2 * J ^ (1.05 : ℝ) + (2 * ((3 * ellOf J : ℕ) : ℝ) + ((2 * md + 1) * ((⌈J ^ 4⌉₊ : ℝ) +
          2 * ((3 * ellOf J : ℕ) : ℝ)) + (⌈J ^ 4⌉₊ : ℝ))) + (⌈J ^ 4⌉₊ : ℝ) + ((3 * ellOf J : ℕ) : ℝ) + 1 ≤ J ^ 6) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJ200 : 200 ≤ J := by linarith
  have hℓ := ell_le hJ1
  have hlog : Real.log J ≤ J := (Real.log_le_sub_one_of_pos hJ0).trans (by linarith)
  have h105 := rpow_le_sq hJ1 (show (1.05 : ℝ) ≤ 2 by norm_num)
  have hr := rpow_le_sq hJ1 (show 1 + γ ≤ 2 by linarith)
  have hr0 : 0 ≤ J ^ (1 + γ) := Real.rpow_nonneg hJ0.le _
  have e52 : J ^ (52 : ℝ) = J ^ 52 := by rw [← Real.rpow_natCast]; norm_num
  have e90 : J ^ (90 : ℝ) = J ^ 90 := by rw [← Real.rpow_natCast]; norm_num
  have hh := half_ge' J
  have g1 : 200 * J ^ 1 ≤ J ^ 2 := pow_big hJ200 1
  have g2 : 200 * J ^ 2 ≤ J ^ 3 := pow_big hJ200 2
  have g3 : 200 * J ^ 3 ≤ J ^ 4 := pow_big hJ200 3
  have g4 : 200 * J ^ 4 ≤ J ^ 5 := pow_big hJ200 4
  have g5 : 200 * J ^ 5 ≤ J ^ 6 := pow_big hJ200 5
  have pJ : J ^ 1 = J := pow_one J
  have p652 := pw hJ1 (show 6 ≤ 52 by norm_num)
  have p288 := pw hJ1 (show 2 ≤ 88 by norm_num)
  have p01 : (1 : ℝ) ≤ J ^ 1 := by rw [pJ]; exact hJ1
  have h28 : 200 ≤ J ^ 28 := hJ200.trans (by simpa using pw hJ1 (show 1 ≤ 28 by norm_num))
  have h88 : 200 ≤ J ^ 88 := hJ200.trans (by simpa using pw hJ1 (show 1 ≤ 88 by norm_num))
  have g80 : 200 * J ^ 52 ≤ J ^ 80 := by
    rw [show J ^ 80 = J ^ 28 * J ^ 52 by ring]; exact mul_le_mul_of_nonneg_right h28 (by positivity)
  have g90 : 200 * J ^ 2 ≤ J ^ 90 := by
    rw [show J ^ 90 = J ^ 88 * J ^ 2 by ring]; exact mul_le_mul_of_nonneg_right h88 (by positivity)
  have hc4 : (⌈J ^ 4⌉₊ : ℝ) < J ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc4' : J ^ 4 ≤ (⌈J ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hc6 : (⌈J ^ 6⌉₊ : ℝ) < J ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc6' : J ^ 6 ≤ (⌈J ^ 6⌉₊ : ℝ) := Nat.le_ceil _
  have hc3' : J ^ 3 ≤ (⌈J ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have e3ℓ : ((3 * ellOf J : ℕ) : ℝ) = 3 * (ellOf J : ℝ) := by push_cast; ring
  refine ⟨by linarith only [hℓ, g1, g2, hc3', pJ, hJ200], by linarith only [hℓ, hh, g80, p652, g1, g2, g3, g4, g5,
    pJ, hJ200], ?_, Nat.ceil_pos.2 (by positivity), ?_, ?_, hc6', by linarith only [hℓ, hh, g80, p652, g1, g2, g3,
    g4, g5, pJ, hJ200], ?_⟩
  · have : (0 : ℝ) ≤ J ^ 2 := by positivity
    rw [e90]; linarith only [h105, g90, this]
  · have : ((3 * ⌈J ^ 4⌉₊ : ℕ) : ℝ) ≤ (⌈J ^ 6⌉₊ : ℝ) := by
      push_cast; linarith only [hc4, hc6', g4, g5, g1, g2, g3, pJ, hJ200]
    exact_mod_cast this
  · rw [e52]; linarith only [hh, g80, hc6, p652, g1, g2, g3, g4, g5, pJ, hJ200]
  · intro md hmd
    have hmd' : (md : ℝ) ≤ K * J + 2 := hmd.trans (by nlinarith only [hlog, hK])
    have hmd0 : (0 : ℝ) ≤ md := Nat.cast_nonneg _
    have q1 : 2 * (md : ℝ) + 1 ≤ (2 * K + 5) * J := by nlinarith only [hmd', hJ1, hK]
    have q2 : (2 * (md : ℝ) + 1) * (J ^ (1 + γ) + 1) ≤ (2 * K + 5) * J * (2 * J ^ 2) :=
      mul_le_mul q1 (by linarith only [hr, g1, pJ, hJ200]) (by positivity) (by positivity)
    have q3 : (2 * K + 5) * J * (2 * J ^ 2) = (4 * K + 10) * J ^ 3 := by ring
    have hk4 : (4 * K + 30) * J ^ 3 ≤ J ^ 4 := by
      rw [show J ^ 4 = J * J ^ 3 by ring]; exact mul_le_mul_of_nonneg_right (by linarith only [hJ, hK]) (by positivity)
    have hK3 : 0 ≤ K * J ^ 3 := by positivity
    have hJ2p : (0 : ℝ) ≤ J ^ 2 := by positivity
    refine ⟨by linarith only [q2, q3, hr, g2, hk4, hc4', hK3, hJ2p], ?_, ?_⟩
    · rw [e3ℓ]
      linarith only [q2, q3, hr, g2, hk4, hK3, h105, hℓ, g1, g3, g4, g5, pJ, hJ200]
    · rw [e3ℓ]
      have q4 : (⌈J ^ 4⌉₊ : ℝ) + 2 * (3 * (ellOf J : ℝ)) ≤ 3 * J ^ 4 := by
        linarith only [hc4, hℓ, g1, g2, g3, pJ, hJ200]
      have q5 : (2 * (md : ℝ) + 1) * ((⌈J ^ 4⌉₊ : ℝ) + 2 * (3 * (ellOf J : ℝ))) ≤ (2 * K + 5) * J * (3 * J ^ 4) :=
        mul_le_mul q1 q4 (by positivity) (by positivity)
      have q6 : (2 * K + 5) * J * (3 * J ^ 4) = (6 * K + 15) * J ^ 5 := by ring
      have q7 : (6 * K + 30) * J ^ 5 ≤ J ^ 6 := by
        rw [show J ^ 6 = J * J ^ 5 by ring]; exact mul_le_mul_of_nonneg_right (by linarith only [hJ, hK]) (by positivity)
      have hK5 : 0 ≤ K * J ^ 5 := by positivity
      linarith only [q5, q6, q7, hK5, h105, hℓ, hc4, g1, g2, g3, g4, pJ, hJ200]

/-- **The conditions on one length.** -/
lemma numJ {K γ₁ ν C₂ εu : ℝ} (hK : 0 ≤ K) (hγν : γ₁ < ν / 2) (hεu : 0 < εu) :
    ∀ᶠ J : ℝ in atTop, C₂ * J ^ γ₁ ≤ J ^ (ν / 2) ∧ J ^ (-2 : ℝ) ≤ εu ∧ 16 * K + 200 ≤ J := by
  filter_upwards [eventually_ge_atTop (16 * K + 200),
    (tendsto_rpow_atTop (sub_pos.2 hγν)).eventually_ge_atTop (max C₂ 0),
    (tendsto_rpow_neg_atTop two_pos).eventually (ge_mem_nhds hεu)] with J hJ h1 h2
  have hJ0 : 0 < J := by linarith
  refine ⟨?_, h2, hJ⟩
  have e : J ^ (ν / 2) = J ^ (ν / 2 - γ₁) * J ^ γ₁ := by rw [← Real.rpow_add hJ0]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1) (Real.rpow_nonneg hJ0.le _)

end QD.M9Full
