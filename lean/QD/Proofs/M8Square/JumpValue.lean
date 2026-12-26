module

public import QD.Proofs.M8Square.JumpSq

/-!
# Lemma 13.10, Step 3: the jump of `b + C_f Q_f`, linear in the `b_i`

Source: ("Expanding the squares in (13.29) bounds the expected absolute jump of `b + C_f Q_f`
by `ℓ_in^{-800}(n_obs⁵ + b_*)`"), pathwise. From the bounds of (13.29) (`QD.M8Square.jump_at`),
`|Δ√b| ≤ ℓ^{-1000} 𝓑` and `‖Δq_i‖₂ ≤ ℓ^{-900} h 𝓑`, with `𝓑 = ℓ^{12} n^{3/2} + 2ρ ∑_{i ∈ s} √b_i`:
`|Δ(b + C Q_f)| ≤ (2 + 4C) ℓ^{-900} (2ℓ^{24} n³ + 8ρ² #s ∑_{i ∈ s} b_i + b + Q_f)` (`abs_jump_value_le`), so that its expectation is
linear in the expectations of the `b_i` and of `b + Q_f` before the correction.
-/

public section

open scoped Matrix

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The real arithmetic: `a(2√b + a) + C · 2c(2√Q + c) ≤ (2 + 4C) ℓ^{-900} (B² + b + Q)` for `a = ℓ^{-1000} B`,
`c = ℓ^{-900} B` and `ℓ ≥ 1`. -/
lemma jump_arith {ℓin B b Q C : ℝ} (hℓ : 1 ≤ ℓin) (hB : 0 ≤ B) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hC : 0 ≤ C) :
    ℓin ^ (-1000 : ℝ) * B * (2 * √b + ℓin ^ (-1000 : ℝ) * B) +
        C * (2 * (ℓin ^ (-900 : ℝ) * B) * (2 * √Q + ℓin ^ (-900 : ℝ) * B)) ≤
      (2 + 4 * C) * ℓin ^ (-900 : ℝ) * (B ^ 2 + b + Q) := by
  have hl0 : 0 < ℓin := by linarith
  set u := ℓin ^ (-900 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hl0.le _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hℓ (by norm_num)
  set v := ℓin ^ (-1000 : ℝ) with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hl0.le _
  have hvu : v ≤ u := Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)
  have hsb := Real.sq_sqrt hb
  have hsQ := Real.sq_sqrt hQ
  have hb' := Real.sqrt_nonneg b
  have hQ' := Real.sqrt_nonneg Q
  -- `2 B √b ≤ B² + b` and `2 B √Q ≤ B² + Q`
  have h1 : 2 * B * √b ≤ B ^ 2 + b := by nlinarith [sq_nonneg (B - √b)]
  have h2 : 2 * B * √Q ≤ B ^ 2 + Q := by nlinarith [sq_nonneg (B - √Q)]
  have hvB : v * B ≤ u * B := mul_le_mul_of_nonneg_right hvu hB
  have hvv : v * v ≤ u := by nlinarith
  have huu : u * u ≤ u := by nlinarith
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have e1 : v * B * (2 * √b + v * B) = v * (2 * B * √b) + (v * v) * B ^ 2 := by ring
  have e2 : C * (2 * (u * B) * (2 * √Q + u * B)) = 2 * C * (u * (2 * B * √Q)) + 2 * C * ((u * u) * B ^ 2) := by
    ring
  rw [e1, e2]
  have k1 : v * (2 * B * √b) ≤ u * (B ^ 2 + b) :=
    (mul_le_mul_of_nonneg_left h1 hv0).trans (mul_le_mul_of_nonneg_right hvu (by positivity))
  have k2 : (v * v) * B ^ 2 ≤ u * B ^ 2 := mul_le_mul_of_nonneg_right hvv hB2
  have k3 : u * (2 * B * √Q) ≤ u * (B ^ 2 + Q) := mul_le_mul_of_nonneg_left h2 hu0
  have k4 : (u * u) * B ^ 2 ≤ u * B ^ 2 := mul_le_mul_of_nonneg_right huu hB2
  have k5 : 0 ≤ u * b := mul_nonneg hu0 hb
  have k6 : 0 ≤ u * Q := mul_nonneg hu0 hQ
  have k7 : 0 ≤ u * B ^ 2 := mul_nonneg hu0 hB2
  nlinarith [mul_le_mul_of_nonneg_left k3 (by linarith : (0 : ℝ) ≤ 2 * C),
    mul_le_mul_of_nonneg_left k4 (by linarith : (0 : ℝ) ≤ 2 * C), mul_nonneg hC k5, mul_nonneg hC k6,
    mul_nonneg hC k7]

/-- **The jump of `b + C Q_f` at a correction, linear in the `b_i`** (proof of Lemma 13.10): from (13.29) with
`𝓑 = ℓ^{12} n^{3/2} + 2ρ ∑_{i ∈ s} √b_i`. -/
theorem abs_jump_value_le (Q : Finset (Fin 3 → ℤ)) (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {ℓin n ρ h C : ℝ}
    (hℓ : 1 ≤ ℓin) (hn : 0 ≤ n) (hρ : 0 ≤ ρ) (hh : 0 < h) (hC : 0 ≤ C) (s : Finset ℕ) (bs : ℕ → ℝ)
    (hbs : ∀ i ∈ s, 0 ≤ bs i)
    (hb : |√(M8.boxdataMass Q G') - √(M8.boxdataMass Q G)| ≤
      ℓin ^ (-1000 : ℝ) * (ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ s, √(bs i)))
    (hq₁ : √(∑ x, ‖M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x‖ ^ 2) ≤
      ℓin ^ (-900 : ℝ) * h * (ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ s, √(bs i)))
    (hq₂ : √(∑ x, ‖M8.boxdataQ₂ Q G' x - M8.boxdataQ₂ Q G x‖ ^ 2) ≤
      ℓin ^ (-900 : ℝ) * h * (ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ s, √(bs i))) :
    |(M8.boxdataMass Q G' + C * M8.boxdataQf h Q G') - (M8.boxdataMass Q G + C * M8.boxdataQf h Q G)| ≤
      (2 + 4 * C) * ℓin ^ (-900 : ℝ) * (2 * ℓin ^ 24 * n ^ 3 + 8 * ρ ^ 2 * s.card * ∑ i ∈ s, bs i +
        M8.boxdataMass Q G + M8.boxdataQf h Q G) := by
  set B := ℓin ^ 12 * n ^ (3 / 2 : ℝ) + 2 * ρ * ∑ i ∈ s, √(bs i) with hBdef
  have hB : 0 ≤ B := by
    have := Finset.sum_nonneg fun i (_ : i ∈ s) => Real.sqrt_nonneg (bs i)
    have : 0 ≤ n ^ (3 / 2 : ℝ) := Real.rpow_nonneg hn _
    positivity
  have hq₁' : √(∑ x, ‖M8.boxdataQ₁ Q G' x - M8.boxdataQ₁ Q G x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * B * h := by
    rw [mul_right_comm]; exact hq₁
  have hq₂' : √(∑ x, ‖M8.boxdataQ₂ Q G' x - M8.boxdataQ₂ Q G x‖ ^ 2) ≤ ℓin ^ (-900 : ℝ) * B * h := by
    rw [mul_right_comm]; exact hq₂
  have h1 := abs_sub_boxdata_le Q G G' hh hC hb hq₁' hq₂'
  have hQf : 0 ≤ M8.boxdataQf h Q G := by
    rw [boxdataQf_eq]
    positivity
  have h2 := jump_arith hℓ hB (boxdataMass_nonneg Q G) hQf hC
  have h3 := sq_boxB_le (ℓin := ℓin) hn s bs hbs (ρ := ρ)
  rw [← hBdef] at h3
  have hc : 0 ≤ (2 + 4 * C) * ℓin ^ (-900 : ℝ) := by
    have : 0 ≤ ℓin ^ (-900 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  refine h1.trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) hc

end QD.M8Square
