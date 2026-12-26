module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The conditions on a large `ℓ_in` in Step 2 of Lemma 13.9

"`m = ⌈C log ℓ_in⌉`, with `C` sufficiently large" and "`μ^m ≤ ℓ_in^{-2C_vol}`".

With `R = ℓ_in^{10^{-16}}`, `L = ℓ_in^{10^{-8}} = R^{10^8}` and `m ≤ R`, the inequalities `h1`, `h2`, `h3` of
`step2_num_at` hold once `R ≥ 2304` and `L ≥ 1728C_s4^{198}(1 + 2C_w) + 1` (`step2_large_conds`); `step2_large` says that
`ℓ_in` eventually satisfies these and `2C_vol log ℓ_in + 2 ≤ R`. `stepM` is the choice `m = ⌈2C_vol log ℓ_in⌉ + 1`, so
`μ^m ℓ_in^{C_vol} ≤ 1` for `μ ≤ 1/2` (`pow_mul_rpow_le_one`).
-/

@[expose] public section

namespace QD.M8Tail

/-- The three inequalities of `step2_num_at` (and `3 ≤ L`, `32m ≤ RL`) from `m ≤ R`, `R ≥ 2304`, `L = R^{10^8}` large. -/
lemma step2_large_conds {R L Cs Cw : ℝ} {m : ℕ} (hR : 2304 ≤ R) (hLR : L = R ^ (10 ^ 8 : ℕ)) (hm : (m : ℝ) ≤ R)
    (hCs : 0 ≤ Cs) (hCw : 0 ≤ Cw) (hK : 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) + 1 ≤ L) :
    3 * m * R ^ 8 ≤ L ^ 5 ∧ 9 * m * R ^ 14 * (16 * m / L ^ 3) ^ 2 ≤ (L ^ 3)⁻¹ ∧
      1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8) ≤ (L ^ 3)⁻¹ ∧ 3 ≤ L ∧ 32 * (m : ℝ) ≤ R * L := by
  have hR1 : 1 ≤ R := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hRL : ∀ n : ℕ, n ≤ 10 ^ 8 → R ^ n ≤ L := fun n hn => hLR ▸ pow_le_pow_right₀ hR1 hn
  have hL1 : 1 ≤ L := hR1.trans (pow_one R ▸ hRL 1 (by norm_num))
  have hL0 : 0 < L := by linarith
  have hLp : ∀ a b : ℕ, a ≤ b → L ^ a ≤ L ^ b := fun a b h => pow_le_pow_right₀ hL1 h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 3 * m * R ^ 8 ≤ R * R * R ^ 8 := by gcongr; linarith
      _ = R ^ 10 := by ring
      _ ≤ L := hRL 10 (by norm_num)
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := hLp 1 5 (by norm_num)
  · have e : 9 * m * R ^ 14 * (16 * m / L ^ 3) ^ 2 = 2304 * m * m * m * R ^ 14 / L ^ 6 := by field_simp; ring
    have e' : (L ^ 3)⁻¹ = L ^ 3 / L ^ 6 := by field_simp
    rw [e, e']
    gcongr
    calc 2304 * m * m * m * R ^ 14 ≤ R * R * R * R * R ^ 14 := by gcongr
      _ = R ^ 18 := by ring
      _ ≤ L := hRL 18 (by norm_num)
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := hLp 1 3 (by norm_num)
  · set A := 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) with hA
    have hA0 : 0 ≤ A := by positivity
    have hR4 : R ^ 4 ≤ L := hRL 4 (by norm_num)
    have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL1
    have hb : 1 + 2 * R ^ 4 * Cw * L ^ 8 ≤ (1 + 2 * Cw) * L ^ 9 := by
      have h1 : 1 ≤ L ^ 9 := one_le_pow₀ hL1
      have h2 : R ^ 4 * L ^ 8 ≤ L ^ 9 := by
        calc R ^ 4 * L ^ 8 ≤ L * L ^ 8 := by gcongr
          _ = L ^ 9 := by ring
      nlinarith
    calc 1728 * Cs * (4 / L) ^ 198 * (1 + 2 * R ^ 4 * Cw * L ^ 8)
        ≤ 1728 * Cs * (4 / L) ^ 198 * ((1 + 2 * Cw) * L ^ 9) := by gcongr
      _ = A * L ^ 9 / L ^ 198 := by rw [hA, div_pow]; field_simp
      _ ≤ L * L ^ 9 / L ^ 198 := by gcongr; linarith
      _ = L ^ 10 / L ^ 198 := by ring
      _ ≤ (L ^ 3)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
        exact hLp _ _ (by norm_num)
  · have : (0 : ℝ) ≤ 1728 * Cs * 4 ^ 198 * (1 + 2 * Cw) := by positivity
    have h3 : (3 : ℝ) ≤ R := by linarith
    calc (3 : ℝ) ≤ R := h3
      _ = R ^ 1 := (pow_one R).symm
      _ ≤ L := hRL 1 (by norm_num)
  · have h32 : (32 : ℝ) ≤ L := by
      calc (32 : ℝ) ≤ R := by linarith
        _ = R ^ 1 := (pow_one R).symm
        _ ≤ L := hRL 1 (by norm_num)
    nlinarith

/-- `ℓ^{10^{-8}} = (ℓ^{10^{-16}})^{10^8}`. -/
lemma rpow_L_eq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) = (ℓ ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ (10 ^ 8 : ℕ) := by
  rw [← Real.rpow_mul_natCast hℓ]
  norm_num

/-- `ℓ_in` is eventually large enough for Step 2. -/
lemma step2_large (Cvol K : ℝ) : ∀ᶠ ℓ : ℝ in Filter.atTop,
    1 ≤ ℓ ∧ 2304 ≤ ℓ ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧ 2 * Cvol * Real.log ℓ + 2 ≤ ℓ ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧
      K ≤ ℓ ^ ((10 : ℝ) ^ (-8 : ℤ)) := by
  have hr0 : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ) := by positivity
  have hr1 : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := by positivity
  have h1 := (tendsto_rpow_atTop hr0).eventually_ge_atTop 2304
  have h2 := ((isLittleO_log_rpow_atTop hr0).const_mul_left (2 * Cvol)).def (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 := (tendsto_rpow_atTop hr1).eventually_ge_atTop K
  have h4 := (tendsto_rpow_atTop hr0).eventually_ge_atTop 4
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), h1, h2, h3, h4] with ℓ hℓ h1 h2 h3 h4
  refine ⟨hℓ, h1, ?_, h3⟩
  have hp : 0 ≤ ℓ ^ ((10 : ℝ) ^ (-16 : ℤ)) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at h2
  have := (Real.le_norm_self _).trans h2
  generalize ℓ ^ ((10 : ℝ) ^ (-16 : ℤ)) = R at *
  linarith

/-- The number of terms `m = ⌈2C_vol log ℓ⌉ + 1`. -/
noncomputable def stepM (Cvol ℓ : ℝ) : ℕ :=
  ⌈2 * Cvol * Real.log ℓ⌉₊ + 1

lemma stepM_le {Cvol ℓ : ℝ} (hC : 0 ≤ Cvol) (hℓ : 1 ≤ ℓ) : (stepM Cvol ℓ : ℝ) ≤ 2 * Cvol * Real.log ℓ + 2 := by
  have h0 : 0 ≤ 2 * Cvol * Real.log ℓ := by have := Real.log_nonneg hℓ; positivity
  have := Nat.ceil_lt_add_one h0
  unfold stepM
  push_cast
  linarith

/-- `μ^m ℓ^{C_vol} ≤ 1` for `0 ≤ μ ≤ 1/2`, `m = stepM C_vol ℓ`. -/
lemma pow_mul_rpow_le_one {Cvol ℓ μ : ℝ} (hℓ : 1 ≤ ℓ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 2) :
    μ ^ stepM Cvol ℓ * ℓ ^ Cvol ≤ 1 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hm : 2 * Cvol * Real.log ℓ ≤ stepM Cvol ℓ := by
    unfold stepM
    push_cast
    linarith [Nat.le_ceil (2 * Cvol * Real.log ℓ)]
  have h2 : ℓ ^ Cvol ≤ 2 ^ stepM Cvol ℓ := by
    rw [Real.rpow_def_of_pos hℓ0, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have hl := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    have hlog := Real.log_nonneg hℓ
    nlinarith
  calc μ ^ stepM Cvol ℓ * ℓ ^ Cvol ≤ (1 / 2) ^ stepM Cvol ℓ * 2 ^ stepM Cvol ℓ :=
        mul_le_mul (pow_le_pow_left₀ hμ0 hμ _) h2 (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

end QD.M8Tail
