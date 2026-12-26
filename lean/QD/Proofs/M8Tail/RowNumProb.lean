module

public import QD.Proofs.M8Tail.RowNum
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The numerics of the martingale events of Step 1 (proof of Lemma 13.9), plan item (c1)

"… with probability at least `1 - Cn³e^{-cℓ_in^{0.001}}`." In `row_union` take the level `u = ℓ_in^{-0.019}h²` and
`K = CR¹²υh⁴K_u²Q` (the rate `CR¹²υh⁶K_u²` of `live_rates` times the length `δ ≤ Qh^{-2}`). Then `u²/(2K) ≥ ℓ_in^{0.001}` once
`8C ≤ ℓ_in^{0.0009}` (`num_prob`), so the bound `4kn e^{-u²/(2K)}` of `row_union` is at most `4kn e^{-ℓ_in^{0.001}}`.
-/

@[expose] public section

namespace QD.M8Tail

/-- **The exponent of the martingale events.** -/
theorem num_prob {L C h Q : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (hh : 0 < h) (hQ1 : 1 ≤ Q) (hQ : Q ≤ L ^ (1 / 10 ^ 7 : ℝ))
    (hA : 8 * C ≤ L ^ (9 / 10000 : ℝ)) :
    L ^ (1 / 1000 : ℝ) ≤ (L ^ (-0.019 : ℝ) * h ^ 2) ^ 2 /
      (2 * (C * M8.radius L ^ 12 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + M8.radius L ^ 4 * Q) ^ 2 * Q)) := by
  set R := M8.radius L
  set P := L ^ (1 / 10 ^ 7 : ℝ) with hPd
  have hL0 : 0 < L := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hL (by norm_num)
  have hR1 : 1 ≤ R := one_le_radius hL
  have hR4 : R ^ 4 ≤ P := radius_pow_le hL (by norm_num)
  have hR12 : R ^ 12 ≤ P := radius_pow_le hL (by norm_num)
  have hKu : 1 + R ^ 4 * Q ≤ 2 * P ^ 2 := by nlinarith
  have hl : 0 < L ^ (-(4 / 100) : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hK0 : 0 < 2 * (C * R ^ 12 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) ^ 2 * Q) := by positivity
  rw [le_div_iff₀ hK0]
  have h1 : 2 * (C * R ^ 12 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) ^ 2 * Q) ≤
      8 * C * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4 := by
    have hKu2 : (1 + R ^ 4 * Q) ^ 2 ≤ (2 * P ^ 2) ^ 2 := by gcongr
    calc _ ≤ 2 * (C * P * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (2 * P ^ 2) ^ 2 * P) := by gcongr
      _ = 8 * C * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4 := by ring
  have h2 : L ^ (1 / 1000 : ℝ) * (8 * C * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4) ≤
      L ^ (1 / 1000 : ℝ) * (L ^ (9 / 10000 : ℝ) * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4) := by gcongr
  have e : L ^ (1 / 1000 : ℝ) * (L ^ (9 / 10000 : ℝ) * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4) =
      L ^ ((1 / 1000 : ℝ) + (9 / 10000 + 1 / 10 ^ 7 * 6 + -(4 / 100))) * h ^ 4 := by
    rw [hPd, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0]
    norm_num
    ring
  have e2 : (L ^ (-0.019 : ℝ) * h ^ 2) ^ 2 = L ^ (-0.038 : ℝ) * h ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    · norm_num
    · ring
  rw [e2]
  calc L ^ (1 / 1000 : ℝ) * (2 * (C * R ^ 12 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + R ^ 4 * Q) ^ 2 * Q))
      ≤ L ^ (1 / 1000 : ℝ) * (8 * C * P ^ 6 * L ^ (-(4 / 100) : ℝ) * h ^ 4) := by gcongr
    _ ≤ _ := h2
    _ = _ := e
    _ ≤ L ^ (-0.038 : ℝ) * h ^ 4 :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)

/-- The bound of `row_union` at these constants. -/
theorem num_union {L C h Q k n : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (hh : 0 < h) (hQ1 : 1 ≤ Q)
    (hQ : Q ≤ L ^ (1 / 10 ^ 7 : ℝ)) (hA : 8 * C ≤ L ^ (9 / 10000 : ℝ)) (hk : 0 ≤ k) (hn : 0 ≤ n) :
    4 * k * n * Real.exp (-(L ^ (-0.019 : ℝ) * h ^ 2) ^ 2 /
      (2 * (C * M8.radius L ^ 12 * L ^ (-(4 / 100) : ℝ) * h ^ 4 * (1 + M8.radius L ^ 4 * Q) ^ 2 * Q))) ≤
      4 * k * n * Real.exp (-(L ^ (1 / 1000 : ℝ))) := by
  gcongr
  rw [neg_div]
  exact neg_le_neg (num_prob hL hC hh hQ1 hQ hA)

end QD.M8Tail
