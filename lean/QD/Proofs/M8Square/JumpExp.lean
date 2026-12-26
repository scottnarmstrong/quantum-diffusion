module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 13.10, Step 3: the expected jump at a correction

Source: ("Expanding the squares in (13.29) bounds the expected absolute jump of `b + C_f Q_f` by
`ℓ_in^{-800}(n_obs⁵ + b_*)`"). The pathwise jump bound `abs_jump_value_le` (`JumpValue`) is already linear in the `b_i` (the
squares are expanded there), so the expectation is taken term by term:

* `integral_abs_jump_le`: from `|J| ≤ κ(c₀ + c₁ ∑_{i ∈ s} b_i + (b + Q_f))` a.s. and `E b_i, E(b + Q_f) ≤ B`:
  `E|J| ≤ κ(c₀ + c₁ #s B + B)`.
* `jump_coeff_le`: with `κ = (2 + 4C)ℓ^{-900}`, `c₀ = 2ℓ^{24}n³`, `c₁ = 8ρ²#s`, `C, ρ ≤ ℓ`, `#s ≤ ℓ²`, `n ≥ 1`, `ℓ ≥ 2`:
  `κ(c₀ + c₁ #s B + B) ≤ ℓ^{-800}(n⁵ + B)`.
-/

@[expose] public section

open MeasureTheory

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The expected absolute jump** (see the module docstring). -/
theorem integral_abs_jump_le [IsProbabilityMeasure P] {J bQ : Ω → ℝ} {bs : ℕ → Ω → ℝ} {s : Finset ℕ}
    {κ c₀ c₁ B : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁) (hJm : AEStronglyMeasurable J P)
    (hJ : ∀ᵐ ω ∂P, |J ω| ≤ κ * (c₀ + c₁ * ∑ i ∈ s, bs i ω + bQ ω))
    (hbsi : ∀ i ∈ s, Integrable (bs i) P) (hbQi : Integrable bQ P) (hbs : ∀ i ∈ s, ∫ ω, bs i ω ∂P ≤ B)
    (hbQ : ∫ ω, bQ ω ∂P ≤ B) :
    ∫ ω, |J ω| ∂P ≤ κ * (c₀ + c₁ * (s.card * B) + B) := by
  have hsum : Integrable (fun ω => ∑ i ∈ s, bs i ω) P := integrable_finsetSum _ hbsi
  have hdom : Integrable (fun ω => κ * (c₀ + c₁ * ∑ i ∈ s, bs i ω + bQ ω)) P :=
    (((integrable_const c₀).add (hsum.const_mul c₁)).add hbQi).const_mul κ
  have hsB : ∫ ω, ∑ i ∈ s, bs i ω ∂P ≤ s.card * B := by
    rw [integral_finsetSum _ hbsi]
    calc ∑ i ∈ s, ∫ ω, bs i ω ∂P ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hbs
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ∫ ω, |J ω| ∂P ≤ ∫ ω, κ * (c₀ + c₁ * ∑ i ∈ s, bs i ω + bQ ω) ∂P :=
        integral_mono_ae (hdom.mono' hJm.norm (hJ.mono fun ω h => by rwa [Real.norm_eq_abs, abs_abs])) hdom hJ
    _ = κ * (c₀ + c₁ * ∫ ω, ∑ i ∈ s, bs i ω ∂P + ∫ ω, bQ ω ∂P) := by
        have h1 : Integrable (fun ω => c₀ + c₁ * ∑ i ∈ s, bs i ω) P := (integrable_const c₀).add (hsum.const_mul c₁)
        rw [integral_const_mul, integral_add h1 hbQi, integral_add (integrable_const c₀) (hsum.const_mul c₁),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ κ * (c₀ + c₁ * (s.card * B) + B) := by
        gcongr

/-- **The jump coefficient** (see the module docstring). -/
theorem jump_coeff_le {ℓ C ρ n k B : ℝ} (hℓ : 2 ≤ ℓ) (hC : C ≤ ℓ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ℓ)
    (hk0 : 0 ≤ k) (hk : k ≤ ℓ ^ 2) (hn : 1 ≤ n) (hB : 0 ≤ B) :
    (2 + 4 * C) * ℓ ^ (-900 : ℝ) * (2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B) ≤
      ℓ ^ (-800 : ℝ) * (n ^ 5 + B) := by
  have hℓ0 : 0 < ℓ := by linarith
  have e : ℓ ^ (-900 : ℝ) = ℓ ^ (-800 : ℝ) * (ℓ ^ 100)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hℓ0.le, ← Real.rpow_add hℓ0]
    norm_num
  have hu : 0 < ℓ ^ (-800 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  rw [e]
  have h100 : 0 < ℓ ^ 100 := by positivity
  have h1 : (2 + 4 * C) * (2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B) ≤ ℓ ^ 100 * (n ^ 5 + B) := by
    have hn3 : n ^ 3 ≤ n ^ 5 := pow_le_pow_right₀ hn (by norm_num)
    have hρk : ρ ^ 2 * k * k ≤ ℓ ^ 6 := by
      have := mul_le_mul (pow_le_pow_left₀ hρ0 hρ 2) (mul_le_mul hk hk hk0 (by positivity)) (by positivity)
        (by positivity)
      calc ρ ^ 2 * k * k = ρ ^ 2 * (k * k) := by ring
        _ ≤ ℓ ^ 2 * (ℓ ^ 2 * ℓ ^ 2) := this
        _ = ℓ ^ 6 := by ring
    have hC' : 2 + 4 * C ≤ 6 * ℓ := by linarith
    have hl1 : 1 ≤ ℓ := by linarith
    have hp1 : 6 * ℓ * (2 * ℓ ^ 24) ≤ ℓ ^ 100 := by
      have : (12 : ℝ) * ℓ ^ 25 ≤ ℓ ^ 4 * ℓ ^ 25 := by
        gcongr
        calc (12 : ℝ) ≤ 2 ^ 4 := by norm_num
          _ ≤ ℓ ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ 4
      calc 6 * ℓ * (2 * ℓ ^ 24) = 12 * ℓ ^ 25 := by ring
        _ ≤ ℓ ^ 4 * ℓ ^ 25 := this
        _ = ℓ ^ 29 := by ring
        _ ≤ ℓ ^ 100 := pow_le_pow_right₀ hl1 (by norm_num)
    have hp2 : 6 * ℓ * (8 * ℓ ^ 6 + 1) ≤ ℓ ^ 100 := by
      have h7 : 1 ≤ ℓ ^ 6 := one_le_pow₀ hl1
      have : (54 : ℝ) * ℓ ^ 7 ≤ ℓ ^ 6 * ℓ ^ 7 := by
        gcongr
        calc (54 : ℝ) ≤ 2 ^ 6 := by norm_num
          _ ≤ ℓ ^ 6 := pow_le_pow_left₀ (by norm_num) hℓ 6
      calc 6 * ℓ * (8 * ℓ ^ 6 + 1) ≤ 6 * ℓ * (8 * ℓ ^ 6 + ℓ ^ 6) := by gcongr
        _ = 54 * ℓ ^ 7 := by ring
        _ ≤ ℓ ^ 6 * ℓ ^ 7 := this
        _ = ℓ ^ 13 := by ring
        _ ≤ ℓ ^ 100 := pow_le_pow_right₀ hl1 (by norm_num)
    have hA : 0 ≤ 2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B := by positivity
    calc (2 + 4 * C) * (2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B)
        ≤ 6 * ℓ * (2 * ℓ ^ 24 * n ^ 5 + (8 * ℓ ^ 6 + 1) * B) := by
          refine mul_le_mul hC' ?_ hA (by positivity)
          have : 8 * ρ ^ 2 * k * (k * B) ≤ 8 * ℓ ^ 6 * B := by
            calc 8 * ρ ^ 2 * k * (k * B) = 8 * (ρ ^ 2 * k * k) * B := by ring
              _ ≤ 8 * ℓ ^ 6 * B := by gcongr
          have h24 : 2 * ℓ ^ 24 * n ^ 3 ≤ 2 * ℓ ^ 24 * n ^ 5 := mul_le_mul_of_nonneg_left hn3 (by positivity)
          nlinarith
      _ = 6 * ℓ * (2 * ℓ ^ 24) * n ^ 5 + 6 * ℓ * (8 * ℓ ^ 6 + 1) * B := by ring
      _ ≤ ℓ ^ 100 * n ^ 5 + ℓ ^ 100 * B := by gcongr
      _ = ℓ ^ 100 * (n ^ 5 + B) := by ring
  calc (2 + 4 * C) * (ℓ ^ (-800 : ℝ) * (ℓ ^ 100)⁻¹) * (2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B)
      = ℓ ^ (-800 : ℝ) * ((ℓ ^ 100)⁻¹ * ((2 + 4 * C) * (2 * ℓ ^ 24 * n ^ 3 + 8 * ρ ^ 2 * k * (k * B) + B))) := by ring
    _ ≤ ℓ ^ (-800 : ℝ) * (n ^ 5 + B) := by
        refine mul_le_mul_of_nonneg_left ?_ hu.le
        rw [inv_mul_le_iff₀ h100]
        exact h1

end QD.M8Square
