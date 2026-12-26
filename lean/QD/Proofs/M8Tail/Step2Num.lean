module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numerics of Step 2 of Lemma 13.9

"In units `h(s')²`, the first sum has row mass at most `mR⁸ℓ_in^{-8·10^{-8}}`." "Allowing one step of `S`, the row mass of this
outside part is at most `CmR^{10}(Cm h̃(s₁)ℓ_in^{2·10^{-8}}/r')^{2q_*} ≤ ℓ_in^{-20·10^{-8}}`." "The sum is at most
`CR⁴ℓ_in^{(6-198.5)·10^{-8}}`."

`step2_bound_le` bounds the right side of `step2_set` by `L^{-3}h(s')²` (`L = ℓ_in^{10^{-8}}`), one third for each term, from:
* `1/(1 - s₁ + η) = h₁²`, `1/(1 - s' + η) = h'²` and `h'² = L⁸h₁²` (the case `h(s')/h(s₁) = ℓ_in^{4·10^{-8}}`);
* `δh₁² ≤ 1` (`δ = s' - s₁ ≤ 1 - s₁ + η`), `γ_{q*} ≤ (xb)^{q*}` with `x ≤ 1` (`x = 16m/L³` in the application);
* `h₁ ≤ ρ`, `2h'/ρ ≤ 4/L`, `μ ≤ 1/2`, `μ^m h'² ≤ 1`;
* three inequalities for large `ℓ_in` (`h1`, `h2`, `h3`).
In the third term `√((5ρ)³)(2h'/ρ)^{200} ≤ 48(4/L)^{198}h'²/√ρ` (`shell_factor_le`), and `δ√h₁ h'²/√ρ ≤ L⁸`.
-/

@[expose] public section

namespace QD.M8Tail

/-- `√((5ρ)³)(2h/ρ)^{200} ≤ 12·4(4/L)^{198}h²/√ρ` when `2h/ρ ≤ 4/L`. -/
lemma shell_factor_le {ρ h L : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hL : 0 < L) (hρh : 2 * h / ρ ≤ 4 / L) :
    Real.sqrt ((5 * ρ) ^ 3) * (2 * h / ρ) ^ 200 ≤ 48 * (4 / L) ^ 198 * (h ^ 2 / Real.sqrt ρ) := by
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hss : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have h1 : Real.sqrt ((5 * ρ) ^ 3) ≤ 12 * (ρ * Real.sqrt ρ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (12 * (ρ * Real.sqrt ρ)) ^ 2 = 144 * ρ ^ 3 := by rw [mul_pow, mul_pow, hss]; ring
    rw [e]
    nlinarith [pow_pos hρ 3]
  have h0 : 0 ≤ 2 * h / ρ := by positivity
  have h2 : (2 * h / ρ) ^ 200 ≤ (4 / L) ^ 198 * (2 * h / ρ) ^ 2 := by
    rw [show (200 : ℕ) = 198 + 2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hρh 198) (by positivity)
  have h3 : 12 * (ρ * Real.sqrt ρ) * ((4 / L) ^ 198 * (2 * h / ρ) ^ 2) =
      48 * (4 / L) ^ 198 * (h ^ 2 / Real.sqrt ρ) := by
    field_simp
    rw [show Real.sqrt ρ ^ 2 = ρ from hss]
    ring
  calc Real.sqrt ((5 * ρ) ^ 3) * (2 * h / ρ) ^ 200 ≤ 12 * (ρ * Real.sqrt ρ) * ((4 / L) ^ 198 * (2 * h / ρ) ^ 2) :=
        mul_le_mul h1 h2 (pow_nonneg h0 _) (by positivity)
    _ = 48 * (4 / L) ^ 198 * (h ^ 2 / Real.sqrt ρ) := h3

/-- The third term of `step2_set`'s bound (the shell sum), at most `h'²/(3L³)`. -/
lemma shell_term_le {m : ℕ} {R δ h₁ h' Cs Cw μ ρ L : ℝ} (hR : 1 ≤ R) (hh₁ : 1 ≤ h₁) (hhh : h' ^ 2 = L ^ 8 * h₁ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ * h₁ ^ 2 ≤ 1) (hρ1 : h₁ ≤ ρ) (hρh : 2 * h' / ρ ≤ 4 / L) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2)
    (hμm : μ ^ m * h' ^ 2 ≤ 1) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hL : 0 < L) (hh' : 0 ≤ h')
    (h3 : 1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8) ≤ (L ^ 3)⁻¹) :
    Cs * h' ^ 2 * (μ ^ m + δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ)) *
        (12 * (Real.sqrt ((5 * ρ) ^ 3) * (2 * h' / ρ) ^ 200)) ≤ (L ^ 3)⁻¹ * h' ^ 2 / 3 := by
  have hρ : 0 < ρ := by linarith
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hs1 : 1 ≤ Real.sqrt ρ := Real.one_le_sqrt.2 (by linarith)
  have hsh : Real.sqrt h₁ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hρ1
  have hsh0 : 0 ≤ Real.sqrt h₁ := Real.sqrt_nonneg _
  have hsq : Real.sqrt h₁ ^ 2 = h₁ := Real.sq_sqrt (by linarith)
  have hF := shell_factor_le hρ hh' hL hρh
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hμ1 : 0 < 1 - μ := by linarith
  -- the bracket times `h'²/√ρ`
  have hA : μ ^ m * (h' ^ 2 / Real.sqrt ρ) ≤ 1 := by
    have : h' ^ 2 / Real.sqrt ρ ≤ h' ^ 2 := div_le_self (by positivity) hs1
    calc μ ^ m * (h' ^ 2 / Real.sqrt ρ) ≤ μ ^ m * h' ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := hμm
  have hB : δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ) * (h' ^ 2 / Real.sqrt ρ) ≤ 2 * R ^ 4 * Cw * L ^ 8 := by
    have e1 : δ * Real.sqrt h₁ * h' ^ 2 / Real.sqrt ρ ≤ L ^ 8 := by
      rw [hhh, div_le_iff₀ hs]
      have hk : δ * Real.sqrt h₁ * (L ^ 8 * h₁ ^ 2) = L ^ 8 * Real.sqrt h₁ * (δ * h₁ ^ 2) := by ring
      rw [hk]
      calc L ^ 8 * Real.sqrt h₁ * (δ * h₁ ^ 2) ≤ L ^ 8 * Real.sqrt h₁ * 1 :=
            mul_le_mul_of_nonneg_left hδ (by positivity)
        _ ≤ L ^ 8 * Real.sqrt ρ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hsh (by positivity)
    have e2 : (1 - μ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hμ1 two_pos]; linarith
    have e3 : δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ) * (h' ^ 2 / Real.sqrt ρ) =
        R ^ 4 * Cw * (1 - μ)⁻¹ * (δ * Real.sqrt h₁ * h' ^ 2 / Real.sqrt ρ) := by
      field_simp
    rw [e3]
    calc R ^ 4 * Cw * (1 - μ)⁻¹ * (δ * Real.sqrt h₁ * h' ^ 2 / Real.sqrt ρ) ≤ R ^ 4 * Cw * 2 * L ^ 8 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left e2 (by positivity)) e1 (by positivity) (by positivity)
      _ = 2 * R ^ 4 * Cw * L ^ 8 := by ring
  have hbr : 0 ≤ μ ^ m + δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ) := by positivity
  calc Cs * h' ^ 2 * (μ ^ m + δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ)) *
        (12 * (Real.sqrt ((5 * ρ) ^ 3) * (2 * h' / ρ) ^ 200))
      ≤ Cs * h' ^ 2 * (μ ^ m + δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ)) *
        (12 * (48 * (4 / L) ^ 198 * (h' ^ 2 / Real.sqrt ρ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by norm_num)) (by positivity)
    _ = 576 * Cs * (4 / L) ^ 198 * h' ^ 2 * (μ ^ m * (h' ^ 2 / Real.sqrt ρ) +
        δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ) * (h' ^ 2 / Real.sqrt ρ)) := by ring
    _ ≤ 576 * Cs * (4 / L) ^ 198 * h' ^ 2 * (1 + 2 * R ^ 4 * Cw * L ^ 8) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = 1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8) * h' ^ 2 / 3 := by ring
    _ ≤ (L ^ 3)⁻¹ * h' ^ 2 / 3 := by gcongr

/-- **The numerics of Step 2**: the bound of `step2_set` is at most `L^{-3}h(s')²`. -/
theorem step2_bound_le {m b q : ℕ} {R A₁ A' δ γ h₁ h' Cs Cw μ ρ L x : ℝ} (hR : 1 ≤ R) (hh₁ : 1 ≤ h₁)
    (hA₁ : A₁⁻¹ = h₁ ^ 2) (hA' : A'⁻¹ = h' ^ 2) (hhh : h' ^ 2 = L ^ 8 * h₁ ^ 2) (hδ0 : 0 ≤ δ)
    (hδ : δ * h₁ ^ 2 ≤ 1) (hq : 1 ≤ q) (hb : 0 < b) (hγ0 : 0 ≤ γ) (hγ : γ ≤ (x * b) ^ q) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hρ1 : h₁ ≤ ρ) (hρh : 2 * h' / ρ ≤ 4 / L) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2)
    (hμm : μ ^ m * h' ^ 2 ≤ 1) (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hL : 0 < L) (hh' : 0 ≤ h')
    (h1 : 3 * m * R ^ 8 ≤ L ^ 5) (h2 : 9 * m * R ^ 14 * x ^ 2 ≤ (L ^ 3)⁻¹)
    (h3 : 1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8) ≤ (L ^ 3)⁻¹) :
    m * (R ^ 4 * (R ^ 4 / A₁)) +
        R ^ 4 / A' * (m * (3 * R ^ 3 * R ^ 3 * δ * γ ^ 2 * h₁ ^ 2 / (b : ℝ) ^ (2 * q)) * R ^ 4) +
        Cs * h' ^ 2 * (μ ^ m + δ * (R ^ 4 * (Cw * Real.sqrt h₁)) / (1 - μ)) *
          (12 * (Real.sqrt ((5 * ρ : ℝ) ^ 3) * (2 * h' / ρ) ^ 200)) ≤ (L ^ 3)⁻¹ * h' ^ 2 := by
  have hT3 := shell_term_le (m := m) hR hh₁ hhh hδ0 hδ hρ1 hρh hμ0 hμ hμm hCs hCw hL hh' h3
  have hL8 : 0 < L ^ 8 := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : 0 ≤ R := by linarith
  -- first term
  have hT1 : m * (R ^ 4 * (R ^ 4 / A₁)) ≤ (L ^ 3)⁻¹ * h' ^ 2 / 3 := by
    rw [div_eq_mul_inv, hA₁]
    have hh1 : h₁ ^ 2 = h' ^ 2 / L ^ 8 := by rw [hhh]; field_simp
    rw [hh1]
    have e : m * (R ^ 4 * (R ^ 4 * (h' ^ 2 / L ^ 8))) = 3 * m * R ^ 8 * (h' ^ 2 / L ^ 8) / 3 := by ring
    have e' : (L ^ 3)⁻¹ * h' ^ 2 / 3 = L ^ 5 * (h' ^ 2 / L ^ 8) / 3 := by field_simp
    rw [e, e']
    gcongr
  -- second term
  have hT2 : R ^ 4 / A' * (m * (3 * R ^ 3 * R ^ 3 * δ * γ ^ 2 * h₁ ^ 2 / (b : ℝ) ^ (2 * q)) * R ^ 4) ≤
      (L ^ 3)⁻¹ * h' ^ 2 / 3 := by
    have hb0 : (0 : ℝ) < (b : ℝ) ^ (2 * q) := pow_pos (by exact_mod_cast hb) _
    have hg2 : γ ^ 2 / (b : ℝ) ^ (2 * q) ≤ x ^ 2 := by
      rw [div_le_iff₀ hb0]
      have : γ ^ 2 ≤ ((x * b) ^ q) ^ 2 := pow_le_pow_left₀ hγ0 hγ 2
      calc γ ^ 2 ≤ ((x * b) ^ q) ^ 2 := this
        _ = x ^ (2 * q) * (b : ℝ) ^ (2 * q) := by rw [← pow_mul, mul_pow, mul_comm q 2]
        _ ≤ x ^ 2 * (b : ℝ) ^ (2 * q) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0 hx1 (by omega)) hb0.le
    rw [div_eq_mul_inv, hA']
    have e : R ^ 4 * h' ^ 2 * (m * (3 * R ^ 3 * R ^ 3 * δ * γ ^ 2 * h₁ ^ 2 / (b : ℝ) ^ (2 * q)) * R ^ 4) =
        3 * m * R ^ 14 * h' ^ 2 * (δ * h₁ ^ 2) * (γ ^ 2 / (b : ℝ) ^ (2 * q)) := by ring
    rw [e]
    calc 3 * m * R ^ 14 * h' ^ 2 * (δ * h₁ ^ 2) * (γ ^ 2 / (b : ℝ) ^ (2 * q))
        ≤ 3 * m * R ^ 14 * h' ^ 2 * 1 * x ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hδ (by positivity)) hg2 (by positivity) (by positivity)
      _ = 9 * m * R ^ 14 * x ^ 2 * h' ^ 2 / 3 := by ring
      _ ≤ (L ^ 3)⁻¹ * h' ^ 2 / 3 := by gcongr
  linarith

end QD.M8Tail
