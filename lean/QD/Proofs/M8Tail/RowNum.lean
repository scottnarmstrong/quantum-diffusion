module

public import QD.Defs.M8.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numerics of Step 1 (proof of Lemma 13.9), plan item (c1)

"… `≤ ℓ_in^{-0.015}h(s')²`." With `R = ℓ_in^{10^{-16}}`, `υ = ℓ_in^{-0.04}`, `Q = (1 - s₁)/(1 - s') ≤ ℓ_in^{10^{-7}}`, the dual
bound `K_u = 1 + R⁴Q`, the weight floor `d = (2R²)⁻¹`, the martingale level `u = ℓ_in^{-0.019}h²`, the residual rate
`CR^{1000}υh⁴K_u` over a time `δ ≤ Qh^{-2}`, the jumps `ℓ_in^{-900}h²K_u/d`, `k` stretches and the Grönwall factor `Q²`:
`num_row` is the bound of `row_glue` (times `w ≤ R² + 1`) below `ℓ_in^{-0.015}h²` once `4k(2C + 4) ≤ ℓ_in^{0.003}`.
All exponents are compared through `P = ℓ_in^{10^{-7}}` (`R^m ≤ P` for `m ≤ 1000`).
-/

@[expose] public section

namespace QD.M8Tail

lemma radius_pow_le {L : ℝ} (hL : 1 ≤ L) {m : ℕ} (hm : m ≤ 1000) :
    M8.radius L ^ m ≤ L ^ (1 / 10 ^ 7 : ℝ) := by
  unfold M8.radius
  rw [← Real.rpow_mul_natCast (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have : (m : ℝ) ≤ 1000 := by exact_mod_cast hm
  rw [zpow_neg, zpow_ofNat]
  nlinarith [show (0 : ℝ) ≤ ((10 : ℝ) ^ 16)⁻¹ by positivity, show ((10 : ℝ) ^ 16)⁻¹ * 1000 ≤ 1 / 10 ^ 7 by norm_num]

lemma one_le_radius {L : ℝ} (hL : 1 ≤ L) : 1 ≤ M8.radius L :=
  Real.one_le_rpow hL (by positivity)

/-- **The bound of `row_glue` below the threshold.** -/
theorem num_row {L C k h Q δ : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hk : 0 ≤ k) (hh : 0 < h) (hQ1 : 1 ≤ Q)
    (hQ : Q ≤ L ^ (1 / 10 ^ 7 : ℝ)) (hδ : 0 ≤ δ) (hδh : δ * h ^ 2 ≤ Q)
    (hkL : 4 * k * (2 * C + 4) ≤ L ^ (0.003 : ℝ)) :
    k * ((2 * (L ^ (-0.019 : ℝ) * h ^ 2) + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * h ^ 4 *
        (1 + M8.radius L ^ 4 * Q) * δ) / ((M8.radius L ^ 2)⁻¹ / 2) +
        L ^ (-900 : ℝ) * h ^ 2 * (1 + M8.radius L ^ 4 * Q) / ((M8.radius L ^ 2)⁻¹ / 2)) *
      Q ^ 2 * (M8.radius L ^ 2 + 1) ≤ L ^ (-0.015 : ℝ) * h ^ 2 := by
  set R := M8.radius L
  set P := L ^ (1 / 10 ^ 7 : ℝ) with hPd
  have hL0 : 0 < L := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hL (by norm_num)
  have hR1 : 1 ≤ R := one_le_radius hL
  have hR2 : R ^ 2 ≤ P := radius_pow_le hL (by norm_num)
  have hR4 : R ^ 4 ≤ P := radius_pow_le hL (by norm_num)
  have hR1000 : R ^ 1000 ≤ P := radius_pow_le hL le_rfl
  have hd : 1 / ((R ^ 2)⁻¹ / 2) = 2 * R ^ 2 := by field_simp
  have hKu : 1 + R ^ 4 * Q ≤ 2 * P ^ 2 := by nlinarith
  have hKu0 : 0 ≤ 1 + R ^ 4 * Q := by positivity
  have e2 : P ^ 4 * L ^ (-(4 / 100) : ℝ) ≤ L ^ (-0.019 : ℝ) := by
    rw [hPd, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have e3 : L ^ (-900 : ℝ) ≤ L ^ (-(4 / 100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hl0 : 0 < L ^ (-0.019 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hl1 : 0 < L ^ (-(4 / 100) : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hl2 : 0 < L ^ (-900 : ℝ) := Real.rpow_pos_of_pos hL0 _
  -- the bracket
  have hX1 : C * R ^ 1000 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) * δ ≤
      h ^ 2 * (2 * C * (P ^ 4 * L ^ (-(4 / 100) : ℝ))) := by
    have : h ^ 4 * δ = h ^ 2 * (δ * h ^ 2) := by ring
    calc C * R ^ 1000 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) * δ
        = C * R ^ 1000 * L ^ (-(4 / 100) : ℝ) * (1 + R ^ 4 * Q) * (h ^ 2 * (δ * h ^ 2)) := by ring
      _ ≤ C * P * L ^ (-(4 / 100) : ℝ) * (2 * P ^ 2) * (h ^ 2 * P) := by gcongr; linarith
      _ = h ^ 2 * (2 * C * (P ^ 4 * L ^ (-(4 / 100) : ℝ))) := by ring
  have hX2 : L ^ (-900 : ℝ) * h ^ 2 * (1 + R ^ 4 * Q) ≤ h ^ 2 * (2 * (P ^ 4 * L ^ (-(4 / 100) : ℝ))) := by
    calc L ^ (-900 : ℝ) * h ^ 2 * (1 + R ^ 4 * Q) ≤ L ^ (-(4 / 100) : ℝ) * h ^ 2 * (2 * P ^ 2) := by gcongr
      _ ≤ L ^ (-(4 / 100) : ℝ) * h ^ 2 * (2 * P ^ 4) := by gcongr; nlinarith
      _ = h ^ 2 * (2 * (P ^ 4 * L ^ (-(4 / 100) : ℝ))) := by ring
  have hB : (2 * (L ^ (-0.019 : ℝ) * h ^ 2) + C * R ^ 1000 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) * δ) /
        ((R ^ 2)⁻¹ / 2) + L ^ (-900 : ℝ) * h ^ 2 * (1 + R ^ 4 * Q) / ((R ^ 2)⁻¹ / 2) ≤
      2 * P * (h ^ 2 * ((2 * C + 4) * L ^ (-0.019 : ℝ))) := by
    rw [← add_div, div_eq_mul_one_div, hd]
    have hsum : 2 * (L ^ (-0.019 : ℝ) * h ^ 2) + C * R ^ 1000 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) * δ +
        L ^ (-900 : ℝ) * h ^ 2 * (1 + R ^ 4 * Q) ≤ h ^ 2 * ((2 * C + 4) * L ^ (-0.019 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * C by linarith)
      nlinarith
    calc _ ≤ h ^ 2 * ((2 * C + 4) * L ^ (-0.019 : ℝ)) * (2 * R ^ 2) := by gcongr
      _ ≤ h ^ 2 * ((2 * C + 4) * L ^ (-0.019 : ℝ)) * (2 * P) := by gcongr
      _ = _ := by ring
  have hQ2 : Q ^ 2 * (R ^ 2 + 1) ≤ 2 * P ^ 3 := by
    have : Q ^ 2 ≤ P ^ 2 := by gcongr
    nlinarith
  calc _ ≤ k * (2 * P * (h ^ 2 * ((2 * C + 4) * L ^ (-0.019 : ℝ)))) * (2 * P ^ 3) := by
        rw [mul_assoc (k * _)]
        gcongr
    _ = 4 * k * (2 * C + 4) * P ^ 4 * L ^ (-0.019 : ℝ) * h ^ 2 := by ring
    _ ≤ L ^ (0.003 : ℝ) * P ^ 4 * L ^ (-0.019 : ℝ) * h ^ 2 := by gcongr
    _ ≤ L ^ (-0.015 : ℝ) * h ^ 2 := by
        have ex : L ^ (0.003 : ℝ) * P ^ 4 * L ^ (-0.019 : ℝ) = L ^ ((0.003 : ℝ) + 1 / 10 ^ 7 * 4 + -0.019) := by
          rw [hPd, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
          norm_num
        rw [ex]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)

end QD.M8Tail
