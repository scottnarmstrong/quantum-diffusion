module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.8: the numerics of the relative change of `C°` at a correction (proof of Lemma 13.8)

"Thus both distances change by at most `ℓ_in^{-700}`." The bound of `relNorm_circ_correction_le` is
`K m (n₁/h₀)²(κ(B₁ + B₂) + ε₂) + K(1 + τn²)ε₂` with `B₁ = ℓ_in^{-1000}`, `B₂ = ℓ_in^{-900}`, `n₁ = C₁h̃ + 2⌈R⌉`,
`m = ⌊(2(C₁h̃ + ⌈R⌉) + 1)³/(c₁h̃)³⌋`, `R = C_p(b' + b_𝒬)(1 + log ℓ_in)^C`.
* `corr_geom_le`: with `Φ = C₁ + 2 + 2R/h̃`, `h̃ ≥ 1` and `h̃ ≤ 2h₀`: `(n₁/h₀)² ≤ (2Φ)²`, `m ≤ (2Φ/c₁)³`.
* `eventually_logpow_le`: `A L^{3·10⁻⁸}(1 + log L)^C ≤ L^{1/100}` for large `L`.
* `eventually_corr_rhs_le`: for `0 ≤ Φ ≤ L^{1/100}`, `ε₂ ≤ L^{-1000}`, `F ≤ 2L^{-1000}`, the bound is `≤ L^{-850}` for large `L`.
-/

@[expose] public section

open Filter Real

namespace QD.M8Distances

/-- **The geometry of the groups** in terms of `Φ = C₁ + 2 + 2R/h̃`. -/
lemma corr_geom_le {C₁ c₁ hT h₀ R : ℝ} (hC₁ : 0 ≤ C₁) (hc₁ : 0 < c₁) (hT1 : 1 ≤ hT) (hh₀ : hT ≤ 2 * h₀) (hR : 0 ≤ R) :
    ((C₁ * hT + 2 * (⌈R⌉₊ : ℕ)) / h₀) ^ 2 ≤ (2 * (C₁ + 2 + 2 * (R / hT))) ^ 2 ∧
      (⌊(2 * (C₁ * hT + (⌈R⌉₊ : ℕ)) + 1) ^ 3 / (c₁ * hT) ^ 3⌋₊ : ℝ) ≤ (2 * (C₁ + 2 + 2 * (R / hT)) / c₁) ^ 3 := by
  have hT0 : 0 < hT := by linarith
  have h₀0 : 0 < h₀ := by linarith
  have hce : ((⌈R⌉₊ : ℕ) : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  have hce0 : (0 : ℝ) ≤ ((⌈R⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRT : R / hT * hT = R := div_mul_cancel₀ R hT0.ne'
  have hRT0 : 0 ≤ R / hT := div_nonneg hR hT0.le
  set Φ := C₁ + 2 + 2 * (R / hT) with hΦ
  have hΦT : Φ * hT = C₁ * hT + 2 * hT + 2 * R := by rw [hΦ, add_mul, add_mul, mul_assoc, hRT]
  have hΦ0 : 0 ≤ Φ := by positivity
  constructor
  · refine pow_le_pow_left₀ (div_nonneg (by positivity) h₀0.le) ?_ 2
    rw [div_le_iff₀ h₀0]
    have : Φ * hT ≤ 2 * Φ * h₀ := by nlinarith
    linarith
  · have hy : 0 < c₁ * hT := mul_pos hc₁ hT0
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_le_div_iff₀ hy hc₁]
    have h1 : 2 * (C₁ * hT + ((⌈R⌉₊ : ℕ) : ℝ)) + 1 ≤ 2 * Φ * hT := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hc₁.le
    linarith

/-- `1 + log L ≤ L^s` for large `L`. -/
lemma eventually_one_add_log_le {s : ℝ} (hs : 0 < s) : ∀ᶠ L : ℝ in atTop, 1 + Real.log L ≤ L ^ s := by
  have h1 := ((isLittleO_log_rpow_atTop hs).def (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 := (tendsto_rpow_atTop hs).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1, h2] with L hL h1 h2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have := (Real.le_norm_self (Real.log L)).trans h1
  linarith

/-- **`A L^{3·10⁻⁸}(1 + log L)^C ≤ L^{1/100}`** for large `L`. -/
lemma eventually_logpow_le (A : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, A * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ C ≤ L ^ (1 / 100 : ℝ) := by
  have hs : 0 < 1 / (200 * C) := by positivity
  have hr : (0 : ℝ) < 1 / 100 - 1 / 200 - 3 / 10 ^ 8 := by norm_num
  have h1 := eventually_one_add_log_le hs
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop A
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1, h2] with L hL h1 h2
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hp : (1 + Real.log L) ^ C ≤ L ^ (1 / 200 : ℝ) := by
    refine (Real.rpow_le_rpow hlog h1 hC.le).trans_eq ?_
    rw [← Real.rpow_mul hL0.le]
    congr 1
    field_simp
  have e : L ^ (1 / 100 : ℝ) = L ^ (1 / 100 - 1 / 200 - 3 / 10 ^ 8 : ℝ) * L ^ (3 / 10 ^ 8 : ℝ) * L ^ (1 / 200 : ℝ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  rw [e]
  have h3 : 0 ≤ (1 + Real.log L) ^ C := Real.rpow_nonneg hlog _
  have h4 : 0 ≤ L ^ (3 / 10 ^ 8 : ℝ) := Real.rpow_nonneg hL0.le _
  calc A * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ C
      ≤ L ^ (1 / 100 - 1 / 200 - 3 / 10 ^ 8 : ℝ) * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h4) h3
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- **The bound of the relative change at a correction is `≤ L^{-850}`** for large `L`. -/
lemma eventually_corr_rhs_le {K c₁ κ : ℝ} (hK : 0 ≤ K) (hc₁ : 0 < c₁) (hκ : 0 ≤ κ) :
    ∀ᶠ L : ℝ in atTop, ∀ Φ : ℝ, 0 ≤ Φ → Φ ≤ L ^ (1 / 100 : ℝ) → ∀ m n₂ ε₂ F : ℝ, 0 ≤ m → m ≤ (2 * Φ / c₁) ^ 3 →
      0 ≤ n₂ → n₂ ≤ (2 * Φ) ^ 2 → 0 ≤ ε₂ → ε₂ ≤ L ^ (-1000 : ℝ) → F ≤ 2 * L ^ (-1000 : ℝ) →
      K * m * n₂ * (κ * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ)) + ε₂) + K * F ≤ L ^ (-850 : ℝ) := by
  set D := 32 * K * (2 * κ + 1) / c₁ ^ 3 + 2 * K with hD
  have hr : (0 : ℝ) < 50 - 1 / 20 := by norm_num
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop D
  filter_upwards [eventually_ge_atTop (1 : ℝ), h2] with L hL h2 Φ hΦ0 hΦ m n₂ ε₂ F hm0 hm hn0 hn hε0 hε hF
  have hL0 : 0 < L := by linarith
  have hY : L ^ (-1000 : ℝ) ≤ L ^ (-900 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hY0 : 0 ≤ L ^ (-1000 : ℝ) := Real.rpow_nonneg hL0.le _
  have hX1 : 1 ≤ L ^ (1 / 20 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hΦ5 : Φ ^ 5 ≤ L ^ (1 / 20 : ℝ) := by
    refine (pow_le_pow_left₀ hΦ0 hΦ 5).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hmn : m * n₂ ≤ 32 / c₁ ^ 3 * L ^ (1 / 20 : ℝ) := by
    calc m * n₂ ≤ (2 * Φ / c₁) ^ 3 * (2 * Φ) ^ 2 := mul_le_mul hm hn hn0 (by positivity)
      _ = 32 / c₁ ^ 3 * Φ ^ 5 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦ5 (by positivity)
  have hbr : κ * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ)) + ε₂ ≤ (2 * κ + 1) * L ^ (-900 : ℝ) := by nlinarith
  have hbr0 : 0 ≤ κ * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ)) + ε₂ := by positivity
  have e : L ^ (-850 : ℝ) = L ^ (50 - 1 / 20 : ℝ) * (L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have hXY0 : 0 ≤ L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ) := by positivity
  have hmain : K * m * n₂ * (κ * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ)) + ε₂) + K * F ≤
      D * (L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ)) := by
    have h1 : K * m * n₂ * (κ * (L ^ (-1000 : ℝ) + L ^ (-900 : ℝ)) + ε₂) ≤
        K * (32 / c₁ ^ 3 * L ^ (1 / 20 : ℝ)) * ((2 * κ + 1) * L ^ (-900 : ℝ)) := by
      rw [mul_assoc K m n₂]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmn hK) hbr hbr0 (by positivity)
    have h2 : K * F ≤ 2 * K * (L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ)) := by
      have : F ≤ 2 * (L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ)) := by
        have := le_mul_of_one_le_left (Real.rpow_nonneg hL0.le (-900 : ℝ)) hX1
        linarith
      nlinarith
    have e2 : K * (32 / c₁ ^ 3 * L ^ (1 / 20 : ℝ)) * ((2 * κ + 1) * L ^ (-900 : ℝ)) =
        32 * K * (2 * κ + 1) / c₁ ^ 3 * (L ^ (1 / 20 : ℝ) * L ^ (-900 : ℝ)) := by ring
    rw [hD, add_mul]
    linarith
  rw [e]
  exact hmain.trans (mul_le_mul_of_nonneg_right h2 hXY0)

end QD.M8Distances
