module

public import QD.Proofs.M8Distances.CorrNum

/-!
# Lemma 13.8: the group size `Φ` at a correction

`phi_le`: with `R = C_p(b' + b_𝒬)(1 + log L)^C`, `b' ≤ C₁h̃L^{3·10⁻⁸}`, `b_𝒬 ≤ C_grid L` and `h̃ ≥ L ≥ 1`,
`Φ = C₁ + 2 + 2R/h̃ ≤ (C₁ + 2 + 2C_p(C₁ + C_grid)) L^{3·10⁻⁸}(1 + log L)^C`, which is `≤ L^{1/100}` for large `L`
(`eventually_logpow_le`).
-/

@[expose] public section

namespace QD.M8Distances

/-- **The group size `Φ` at a correction.** -/
lemma phi_le {C₁ Cp Cg C L hT b' bQ : ℝ} (hC₁ : 0 ≤ C₁) (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hLT : L ≤ hT) (hb' : b' ≤ C₁ * hT * L ^ (3 / 10 ^ 8 : ℝ)) (hbQ : bQ ≤ Cg * L) (hbQ0 : 0 ≤ bQ) :
    C₁ + 2 + 2 * (Cp * (b' + bQ) * (1 + Real.log L) ^ C / hT) ≤
      (C₁ + 2 + 2 * Cp * (C₁ + Cg)) * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ C := by
  have hT0 : 0 < hT := by linarith
  have hP : 1 ≤ L ^ (3 / 10 ^ 8 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hQ : 1 ≤ (1 + Real.log L) ^ C := Real.one_le_rpow (by linarith [Real.log_nonneg hL]) hC
  set P := L ^ (3 / 10 ^ 8 : ℝ)
  set Q := (1 + Real.log L) ^ C
  have hCg : 0 ≤ Cg := by
    by_contra h
    push Not at h
    nlinarith
  have hsum : b' + bQ ≤ (C₁ + Cg) * hT * P := by
    have h1 : Cg * L ≤ Cg * hT * P := by
      have := mul_le_mul_of_nonneg_left hLT hCg
      nlinarith
    nlinarith
  have hdiv : Cp * (b' + bQ) * Q / hT ≤ Cp * (C₁ + Cg) * P * Q := by
    rw [div_le_iff₀ hT0]
    have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hCp (by linarith : (0 : ℝ) ≤ Q))
    nlinarith
  have hPQ : 1 ≤ P * Q := one_le_mul_of_one_le_of_one_le hP hQ
  have h2 : C₁ + 2 ≤ (C₁ + 2) * (P * Q) := le_mul_of_one_le_right (by linarith) hPQ
  nlinarith

end QD.M8Distances
