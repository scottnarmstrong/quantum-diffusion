module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 13.8: the far-sum error at a correction

`corr_eps_le`: with `p = 4C_vol + 1000`, `N ≤ |Λ| ≤ ℓ_in^{C_vol}`, `n³ ≤ ℓ_in^{C_vol}` and `τ ≤ 1`, the far-sum error
`ε₂ = N|Λ|²ℓ_in^{-p}` of `relNorm_circ_correction_le` is `≤ ℓ_in^{-1000}`, and `(1 + τn²)ε₂ ≤ 2ℓ_in^{-1000}`.
-/

@[expose] public section

namespace QD.M8Distances

/-- **The far-sum error at a correction.** -/
lemma corr_eps_le {L Cvol N c τ n : ℝ} (hL : 1 ≤ L) (hN0 : 0 ≤ N) (hNc : N ≤ c) (hc : c ≤ L ^ Cvol)
    (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hn3 : n ^ 3 ≤ L ^ Cvol) :
    0 ≤ N * (c ^ 2 * L ^ (-(4 * Cvol + 1000))) ∧ N * (c ^ 2 * L ^ (-(4 * Cvol + 1000))) ≤ L ^ (-1000 : ℝ) ∧
      (1 + τ * n ^ 2) * (N * (c ^ 2 * L ^ (-(4 * Cvol + 1000)))) ≤ 2 * L ^ (-1000 : ℝ) := by
  have hL0 : 0 < L := by linarith
  set X := L ^ (-(4 * Cvol + 1000)) with hXdef
  set P := L ^ Cvol with hPdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hL0.le _
  have hc0 : 0 ≤ c := hN0.trans hNc
  have hP1 : 1 ≤ P := by nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) hn 3]
  have e : P ^ (4 : ℕ) * X = L ^ (-1000 : ℝ) := by
    rw [hPdef, hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    congr 1
    push_cast
    ring
  have h1 : N * c ^ 2 ≤ P ^ 3 :=
    calc N * c ^ 2 ≤ c * c ^ 2 := mul_le_mul_of_nonneg_right hNc (sq_nonneg _)
      _ = c ^ 3 := by ring
      _ ≤ P ^ 3 := pow_le_pow_left₀ hc0 hc 3
  have hε : N * (c ^ 2 * X) ≤ P ^ 3 * X := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hX0
  have hP34 : P ^ 3 * X ≤ P ^ 4 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by norm_num)) hX0
  have hε0 : 0 ≤ N * (c ^ 2 * X) := by positivity
  have hn2 : τ * n ^ 2 ≤ P := by
    have h2 : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
    have h3 : τ * n ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg n]
    linarith
  refine ⟨hε0, by linarith, ?_⟩
  have h4 : (1 + τ * n ^ 2) * (N * (c ^ 2 * X)) ≤ (2 * P) * (P ^ 3 * X) :=
    mul_le_mul (by linarith) hε hε0 (by positivity)
  have e2 : (2 * P) * (P ^ 3 * X) = 2 * (P ^ 4 * X) := by ring
  linarith

end QD.M8Distances
