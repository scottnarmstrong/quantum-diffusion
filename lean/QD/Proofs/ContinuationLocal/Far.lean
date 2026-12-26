module

public import QD.Proofs.ContinuationLocal.Trunc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 11.3: the numbers of the second approximation

Step 3-4 at the scale `(n + M)`: exponential conjugation bounds every block beyond
`w = (P + 10) R (1 + 4R⁴h₀²)/c` by `2b₂ e^{-(P+10)R} ≤ 2b₂ (n + M)^{-(P+10)}` (`log(n + M) ≤ R`), so the block row sums beyond `w`
are at most `(n + M)^{5-P}` even after counting all sites; the final radius is below `n''/100 = h₀⁷/100` when `R^{10} ≤ 2h₀`.
-/

@[expose] public section

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The block row sums beyond `w` of the exponential bound. -/
theorem far_row {n : ℕ} (hΛ : IsCubeOfSide Λ n) {W R P x b₂ w cE : ℝ} (hn : (n : ℝ) ≤ W) (hW4 : 4 ≤ W)
    (hR1 : 1 ≤ R) (hRW : R ≤ W) (hlog : Real.log W ≤ R) (hx0 : 0 ≤ x) (hxW : x ≤ W) (hb₂0 : 0 < b₂)
    (hb₂ : b₂ ≤ 4 * R ^ 2 * x ^ 2) (hcE : 0 < cE) (hw : w = (P + 10) * R * (1 + 4 * R ^ 4 * x ^ 2) / cE)
    (hP : 0 ≤ P) (x' : Λ) :
    ∑ y : Λ, (if w < (supDist x'.1 y.1 : ℝ) then 2 * b₂ * Real.exp (-(cE * supDist x'.1 y.1) / (1 + R ^ 2 * b₂))
      else 0) ≤ W ^ 5 * W ^ (-P) := by
  have hW0 : 0 < W := by linarith
  set T := 2 * b₂ * Real.exp (-((P + 10) * R)) with hT
  have hden : 0 < 1 + R ^ 2 * b₂ := by positivity
  have hden' : 1 + R ^ 2 * b₂ ≤ 1 + 4 * R ^ 4 * x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb₂ (sq_nonneg R)
    nlinarith
  have hpt : ∀ y : Λ, (if w < (supDist x'.1 y.1 : ℝ) then
      2 * b₂ * Real.exp (-(cE * supDist x'.1 y.1) / (1 + R ^ 2 * b₂)) else 0) ≤ T := by
    intro y
    have hT0 : 0 ≤ T := by positivity
    split_ifs with h
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
      have h1 : cE * w = (P + 10) * R * (1 + 4 * R ^ 4 * x ^ 2) := by rw [hw]; field_simp
      have h2 : (P + 10) * R * (1 + R ^ 2 * b₂) ≤ (P + 10) * R * (1 + 4 * R ^ 4 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hden' (by positivity)
      have h3 : cE * w ≤ cE * (supDist x'.1 y.1 : ℝ) := mul_le_mul_of_nonneg_left h.le hcE.le
      linarith
    · exact hT0
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard := card_le_of_cube hΛ
  have hcard' : ((2 * n + 1 : ℝ)) ^ 3 ≤ 27 * W ^ 3 := by
    have h1 : (2 * n + 1 : ℝ) ≤ 3 * W := by linarith
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith
  have hexp : Real.exp (-((P + 10) * R)) ≤ W ^ (-(P + 10)) := by
    rw [Real.rpow_def_of_pos hW0]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have hb4 : b₂ ≤ 4 * W ^ 4 := by
    have h1 : R ^ 2 * x ^ 2 ≤ W ^ 2 * W ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hRW 2) (pow_le_pow_left₀ hx0 hxW 2) (by positivity) (by positivity)
    nlinarith
  have hsplit : W ^ (-(P + 10)) = W ^ (-P) * (W ^ 10)⁻¹ := by
    rw [neg_add, Real.rpow_add hW0, Real.rpow_neg hW0.le (10 : ℝ)]
    norm_cast
  have hWP : 0 ≤ W ^ (-P) := Real.rpow_nonneg hW0.le _
  have hW10 : 216 * W ^ 7 * (W ^ 10)⁻¹ ≤ W ^ 5 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (216 : ℝ) ≤ W ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hW4 8)
    have e : W ^ 5 * W ^ 10 = W ^ 8 * W ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  calc (Fintype.card Λ : ℝ) * T ≤ (27 * W ^ 3) * (2 * (4 * W ^ 4) * W ^ (-(P + 10))) := by
        refine mul_le_mul (hcard.trans hcard') ?_ (by positivity) (by positivity)
        rw [hT]
        exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    _ = (216 * W ^ 7 * (W ^ 10)⁻¹) * W ^ (-P) := by rw [hsplit]; ring
    _ ≤ W ^ 5 * W ^ (-P) := mul_le_mul_of_nonneg_right hW10 hWP

/-- The final radius of the second approximation. -/
theorem far_radius {B P' cE Cg x R : ℝ} (hP' : 0 ≤ P') (hcE : 0 < cE) (hCg : 0 ≤ Cg) (hx : 1 ≤ x)
    (hR : 1 ≤ R) (hR10 : R ^ 10 ≤ 2 * x) (hxA : 200 * (64 * B ^ 2 * (5 * P' / cE + 1)) + 2000 * Cg ≤ x) :
    32 * (B * R) ^ 2 * (P' * R * (1 + 4 * R ^ 4 * x ^ 2) / cE + 1) + 5 * (2 * Cg * x) ≤ x ^ (7 : ℝ) / 100 := by
  have hR5 : 1 ≤ R ^ 5 * x ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (one_le_pow₀ hx)
  have h1 : P' * R * (1 + 4 * R ^ 4 * x ^ 2) / cE + 1 ≤ (5 * P' / cE + 1) * (R ^ 5 * x ^ 2) := by
    have e : P' * R * (1 + 4 * R ^ 4 * x ^ 2) / cE = P' / cE * (R + 4 * (R ^ 5 * x ^ 2)) := by ring
    rw [e]
    have hRR : R ≤ R ^ 5 * x ^ 2 := by
      have : R ≤ R ^ 5 := by
        calc R = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ 5 := pow_le_pow_right₀ hR (by norm_num)
      nlinarith [one_le_pow₀ (n := 2) hx]
    have hq : 0 ≤ P' / cE := div_nonneg hP' hcE.le
    have e2 : (5 * P' / cE + 1) * (R ^ 5 * x ^ 2) = P' / cE * (5 * (R ^ 5 * x ^ 2)) + R ^ 5 * x ^ 2 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left (show R + 4 * (R ^ 5 * x ^ 2) ≤ 5 * (R ^ 5 * x ^ 2) by linarith) hq
    linarith
  have hR7 : R ^ 7 ≤ 2 * x := le_trans (pow_le_pow_right₀ hR (by norm_num)) hR10
  set A := 64 * B ^ 2 * (5 * P' / cE + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have h2 : 32 * (B * R) ^ 2 * (P' * R * (1 + 4 * R ^ 4 * x ^ 2) / cE + 1) ≤ A * x ^ 3 := by
    have hc : 0 ≤ 32 * (B * R) ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left h1 hc).trans ?_
    have e : 32 * (B * R) ^ 2 * ((5 * P' / cE + 1) * (R ^ 5 * x ^ 2)) =
        32 * B ^ 2 * (5 * P' / cE + 1) * x ^ 2 * R ^ 7 := by ring
    rw [e, hA]
    have hk : 0 ≤ 32 * B ^ 2 * (5 * P' / cE + 1) * x ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hR7 hk
    nlinarith
  have hx7 : x ^ (7 : ℝ) = x ^ 7 := by norm_cast
  rw [hx7]
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have h3 : 200 * A * x ^ 3 ≤ x ^ 7 := by
    have : 200 * A * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hx3
    have e : x * x ^ 3 = x ^ 4 := by ring
    have h4 : x ^ 4 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
    linarith
  have h4 : 2000 * Cg * x ≤ x ^ 7 := by
    have : 2000 * Cg * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h5 : x * x ≤ x ^ 7 := by
      rw [← sq]
      exact pow_le_pow_right₀ hx (by norm_num)
    linarith
  linarith

end QD.ContinuationLocal
