module

public import QD.Proofs.M8Tail.Step3Zero

/-!
# The numerics of Step 3 of Lemma 13.9

In units `h(s')²`, with `L = ℓ_in^{10^{-8}}`:
* `step3_card_num`: the far parts of `X₀` and of `𝒫` (`|Λ|R²(1 + r/K)^{-q}(1 + R⁴)`) are at most `L^{-3}/4` for `r ≥ ℓ_in L/4`
  (`zero_num` with `2C_pr` and `2r`);
* `step3_shell_num`: the shell sum `C_s δR²√(54K)·12√((5ρ)³)(2h'/ρ)^{200}` is at most `L^{-3}/4` for `δℓ_in² ≤ 1`,
  `h' ≤ L⁴ℓ_in`, `h'L/2 ≤ ρ ≤ L⁶ℓ_in` ("the same shell sum as in Step 2 [...] since `h(s')/h(s₀) ≤ ℓ_in^{4·10^{-8}}`");
* `step3_jump_num`: the jump term `ϑ²R⁶ℓ_in^{-900}h(s₀)²` of `step3_far_le` is at most `L^{-3}/2`.
-/

@[expose] public section

namespace QD.M8Tail

/-- The far parts of `X₀` and of `𝒫` in units `h²`. -/
lemma step3_card_num {ℓ Cpr q Cvol N R h δ : ℝ} {r : ℕ} (hℓ : 1 ≤ ℓ) (hC : 0 < Cpr) (hq : 0 < q)
    (hr : ℓ * ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) / 4 ≤ r) (hN0 : 0 ≤ N) (hN : N ≤ ℓ ^ Cvol) (hR1 : 1 ≤ R) (hR : R ^ 2 ≤ ℓ)
    (h8R : 8 * R ^ 4 ≤ ℓ) (hh : 1 ≤ h) (hδ : δ ≤ 1)
    (hbig : (2 * (2 * Cpr) * q) ^ q * (ℓ ^ (Cvol + 1) * ℓ) ≤
      ℓ ^ (q * (10 : ℝ) ^ (-8 : ℤ)) * ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) :
    N * (R ^ 2 * (1 + r / (Cpr * q * ℓ)) ^ (-q)) + R ^ 4 * h ^ 2 * (δ * (N * (R ^ 2 * (1 + r / (Cpr * q * ℓ)) ^ (-q)))) ≤
      h ^ 2 * (ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) / 4) := by
  have hℓ0 : 0 < ℓ := by linarith
  set c := R ^ 2 * (1 + r / (Cpr * q * ℓ)) ^ (-q) with hc
  have hc0 : 0 ≤ c := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have e : (1 + ((2 * r : ℕ) : ℝ) / (2 * Cpr * q * ℓ)) = 1 + r / (Cpr * q * ℓ) := by
    push_cast
    field_simp
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  have hN' : 4 * (N * (1 + R ^ 4)) ≤ ℓ ^ (Cvol + 1) := by
    rw [Real.rpow_add_one hℓ0.ne']
    have : 4 * (1 + R ^ 4) ≤ ℓ := by linarith
    nlinarith [Real.rpow_nonneg hℓ0.le Cvol]
  have hz := zero_num (ρ := 2 * r) (N := 4 * (N * (1 + R ^ 4))) (Cpr := 2 * Cpr) hℓ (by positivity) hq
    (by push_cast; linarith) hN' hR hbig
  rw [e, ← hc] at hz
  have hNc : 0 ≤ N * c := mul_nonneg hN0 hc0
  have h1 : R ^ 4 * h ^ 2 * (δ * (N * c)) ≤ R ^ 4 * h ^ 2 * (N * c) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hNc hδ) (by positivity)
  have h2 : N * c ≤ h ^ 2 * (N * c) := le_mul_of_one_le_left hNc (one_le_pow₀ hh)
  have h3 : N * c * (1 + R ^ 4) ≤ ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) / 4 := by
    rw [show N * c * (1 + R ^ 4) = 4 * (N * (1 + R ^ 4)) * c / 4 by ring]
    exact div_le_div_of_nonneg_right hz (by norm_num)
  calc _ ≤ h ^ 2 * (N * c) + R ^ 4 * h ^ 2 * (N * c) := add_le_add h2 h1
    _ = h ^ 2 * (N * c * (1 + R ^ 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg h)

/-- The shell sum of Step 3 in units `h²`. -/
lemma step3_shell_num {ℓ L R Cs A h δ : ℝ} {ρ : ℕ} (hℓ : 1 ≤ ℓ) (hL : 1 ≤ L) (hR : R ^ 2 ≤ L)
    (hCs : 0 ≤ Cs) (hA : 0 ≤ A) (hδ0 : 0 ≤ δ) (hδ : δ * ℓ ^ 2 ≤ 1) (hh0 : 0 < h) (hh : h ≤ L ^ 4 * ℓ)
    (hρu : (ρ : ℝ) ≤ L ^ 6 * ℓ) (hρl : h * L ≤ 2 * ρ) (hbig : 1440 * 4 ^ 199 * Cs * A ≤ L) :
    Cs * h ^ 2 * (δ * (R ^ 2 * (A * Real.sqrt ℓ))) * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h / ρ) ^ 200)) ≤
      h ^ 2 * (L ^ 3)⁻¹ / 4 := by
  have hL0 : 0 < L := by linarith
  have hρ0 : 0 < (ρ : ℝ) := by nlinarith
  set t := 2 * h / ρ with ht
  have ht0 : 0 ≤ t := by positivity
  have htL : t ≤ 4 / L := by
    rw [ht, div_le_div_iff₀ hρ0 hL0]
    nlinarith
  have hρt : (ρ : ℝ) * t = 2 * h := by
    rw [ht]
    field_simp
  have hsq : Real.sqrt ((5 * ρ : ℝ) ^ 3) = 5 * ρ * Real.sqrt (5 * ρ) := by
    rw [show (5 * ρ : ℝ) ^ 3 = (5 * ρ) ^ 2 * (5 * ρ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hs5 : Real.sqrt ℓ * Real.sqrt (5 * ρ) ≤ 3 * L ^ 3 * ℓ := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [show 3 * L ^ 3 * ℓ = Real.sqrt ((3 * L ^ 3 * ℓ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : (0 : ℝ) ≤ L ^ 6 * ℓ := by positivity
    have h6 : L ^ 6 * ℓ ≤ L ^ 6 * ℓ * ℓ := le_mul_of_one_le_right this hℓ
    nlinarith
  have hδh : R ^ 2 * (δ * ℓ * h) ≤ L * L ^ 4 := by
    have h1 : δ * ℓ * h ≤ L ^ 4 := by
      calc δ * ℓ * h ≤ δ * ℓ * (L ^ 4 * ℓ) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = L ^ 4 * (δ * ℓ ^ 2) := by ring
        _ ≤ L ^ 4 * 1 := mul_le_mul_of_nonneg_left hδ (by positivity)
        _ = L ^ 4 := mul_one _
    exact mul_le_mul hR h1 (by positivity) hL0.le
  have ht199 : t ^ 199 ≤ (4 / L) ^ 199 := pow_le_pow_left₀ ht0 htL 199
  have e1 : Cs * h ^ 2 * (δ * (R ^ 2 * (A * Real.sqrt ℓ))) * (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * t ^ 200)) =
      60 * Cs * A * h ^ 2 * (R ^ 2 * δ) * (Real.sqrt ℓ * Real.sqrt (5 * ρ)) * (ρ * t) * t ^ 199 := by
    rw [hsq]
    ring
  have h2 : 60 * Cs * A * h ^ 2 * (R ^ 2 * δ) * (Real.sqrt ℓ * Real.sqrt (5 * ρ)) * (ρ * t) * t ^ 199 ≤
      60 * Cs * A * h ^ 2 * (R ^ 2 * δ) * (3 * L ^ 3 * ℓ) * (2 * h) * (4 / L) ^ 199 := by
    rw [hρt]
    gcongr
  have e2 : 60 * Cs * A * h ^ 2 * (R ^ 2 * δ) * (3 * L ^ 3 * ℓ) * (2 * h) * (4 / L) ^ 199 =
      h ^ 2 * (360 * 4 ^ 199 * Cs * A) * L ^ 3 * (R ^ 2 * (δ * ℓ * h)) / L ^ 199 := by
    rw [div_pow]
    ring
  have h3 : h ^ 2 * (360 * 4 ^ 199 * Cs * A) * L ^ 3 * (R ^ 2 * (δ * ℓ * h)) / L ^ 199 ≤
      h ^ 2 * (L / 4) * L ^ 3 * (L * L ^ 4) / L ^ 199 := by
    gcongr
    linarith
  have e3 : h ^ 2 * (L / 4) * L ^ 3 * (L * L ^ 4) / L ^ 199 = h ^ 2 * (L ^ 190)⁻¹ / 4 := by
    field_simp
  have h4 : (L ^ 190)⁻¹ ≤ (L ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))
  rw [e1]
  calc _ ≤ _ := h2
    _ = _ := e2
    _ ≤ _ := h3
    _ = _ := e3
    _ ≤ h ^ 2 * (L ^ 3)⁻¹ / 4 := by gcongr

/-- The jump term of Step 3: `ϑ²R⁶ℓ^{-900}h₀² ≤ L^{-3}/2` for `ϑ, R ≤ ℓ`, `h₀ ≤ ℓ` and `2ℓ^{-1} ≤ L^{-3}`. -/
lemma step3_jump_num {ℓ θ R h₀ : ℝ} (hℓ : 1 ≤ ℓ) (hθ0 : 0 ≤ θ) (hθ : θ ≤ ℓ) (hR1 : 1 ≤ R) (hR : R ≤ ℓ)
    (hh : h₀ ^ 2 ≤ ℓ ^ 2) (hbig : 2 * ℓ⁻¹ ≤ ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ)))) :
    θ * (R ^ 2 / (R ^ 2)⁻¹) * (ℓ ^ (-900 : ℝ) * h₀ ^ 2 * (θ * (R / R⁻¹))) ≤
      ℓ ^ (-(3 * (10 : ℝ) ^ (-8 : ℤ))) / 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hR0 : 0 < R := by linarith
  have e : θ * (R ^ 2 / (R ^ 2)⁻¹) * (ℓ ^ (-900 : ℝ) * h₀ ^ 2 * (θ * (R / R⁻¹))) =
      θ ^ 2 * R ^ 6 * h₀ ^ 2 * ℓ ^ (-900 : ℝ) := by
    field_simp
  have h1 : θ ^ 2 * R ^ 6 * h₀ ^ 2 ≤ ℓ ^ 2 * ℓ ^ 6 * ℓ ^ 2 := by gcongr
  have e2 : ℓ ^ 2 * ℓ ^ 6 * ℓ ^ 2 * ℓ ^ (-900 : ℝ) = ℓ ^ (-890 : ℝ) := by
    rw [show ℓ ^ 2 * ℓ ^ 6 * ℓ ^ 2 = ℓ ^ (10 : ℝ) by norm_cast; ring, ← Real.rpow_add hℓ0]
    norm_num
  have h2 : ℓ ^ (-890 : ℝ) ≤ ℓ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)
  rw [Real.rpow_neg_one] at h2
  rw [e]
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hℓ0.le (-900 : ℝ))
  rw [e2] at h3
  linarith

/-- `R² ≤ L` for `R = ℓ^{10^{-16}}`, `L = ℓ^{10^{-8}}`. -/
lemma radius_sq_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : M8.radius ℓ ^ 2 ≤ ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) := by
  unfold M8.radius
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)

/-- The geometry of the case `s₁ = s₀` (`τ₀ = 1 - s₀ = ℓ^{-2}`, `τ = 1 - s'`, `h = h(s')`, `h̃ = h̃(s')`): from
`τ₀ + η ≤ L⁸(τ + η)` and `h̃ ≤ hL`, `h ≤ L⁴ℓ`, `h ≤ h̃` and `ϑ = τ₀/τ ≤ L^{10}`. -/
lemma step3_geom {ℓ L η τ₀ τ h ht : ℝ} (hℓ : 1 ≤ ℓ) (hL1 : 1 ≤ L) (hτ₀ : τ₀ * ℓ ^ 2 = 1) (hη : 0 < η)
    (hτ : 0 < τ) (hcase : τ₀ + η ≤ (τ + η) * L ^ 8) (hh0 : 0 ≤ h) (hh : h ^ 2 = (τ + η)⁻¹)
    (hht0 : 0 ≤ ht) (hht : ht ^ 2 = τ⁻¹) (hrange : ht ≤ h * L) :
    h ≤ L ^ 4 * ℓ ∧ h ≤ ht ∧ τ₀ / τ ≤ L ^ 10 := by
  have hτ₀0 : 0 < τ₀ := by
    by_contra hc
    nlinarith
  have hsq : h ^ 2 ≤ (L ^ 4 * ℓ) ^ 2 := by
    rw [hh, inv_eq_one_div, div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = τ₀ * ℓ ^ 2 := hτ₀.symm
      _ ≤ (τ₀ + η) * ℓ ^ 2 := by nlinarith
      _ ≤ ((τ + η) * L ^ 8) * ℓ ^ 2 := mul_le_mul_of_nonneg_right hcase (sq_nonneg ℓ)
      _ = (L ^ 4 * ℓ) ^ 2 * (τ + η) := by ring
  have h1 : h ≤ L ^ 4 * ℓ := (pow_le_pow_iff_left₀ hh0 (by positivity) two_ne_zero).1 hsq
  have h2 : h ≤ ht := by
    have : h ^ 2 ≤ ht ^ 2 := by
      rw [hh, hht]
      exact inv_anti₀ hτ (by linarith)
    exact (pow_le_pow_iff_left₀ hh0 hht0 two_ne_zero).1 this
  refine ⟨h1, h2, ?_⟩
  have h3 : ht ^ 2 ≤ h ^ 2 * L ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hht0 hrange 2
  have h4 : h ^ 2 * L ^ 2 ≤ (L ^ 4 * ℓ) ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
  rw [div_eq_mul_inv, ← hht]
  calc τ₀ * ht ^ 2 ≤ τ₀ * ((L ^ 4 * ℓ) ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h4) hτ₀0.le
    _ = L ^ 10 * (τ₀ * ℓ ^ 2) := by ring
    _ = L ^ 10 := by rw [hτ₀, mul_one]

/-- `L^{10} ≤ ℓ` for `L = ℓ^{10^{-8}}`. -/
lemma L_pow_ten_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : (ℓ ^ ((10 : ℝ) ^ (-8 : ℤ))) ^ 10 ≤ ℓ := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)).trans_eq (Real.rpow_one ℓ)

end QD.M8Tail
