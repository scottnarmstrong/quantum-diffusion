module

public import QD.Proofs.M8Distances.CorrNum

/-!
# Lemma 13.8, Step 3 (side condition): `(n₁/h₀)² ≤ ℓ_in^{0.001}` for the groups

The groups of the localization have sides `n₁ = C₁h̃ + 2d` with `d ≥ C₁h̃ + D_𝒬` and
`D_𝒬 ≤ C(b' + C_grid ℓ_in)(1 + log ℓ_in)^C`, `b' ≍ h̃ ℓ_in^{3·10⁻⁸}`, `h̃ ≤ 2h ≤ 4h₀`, `h₀ ≥ ℓ_in/2`: so
`n₁ ≤ h₀ · K₀ ℓ_in^{3·10⁻⁸}(1 + log ℓ_in)^k`, and then `(n₁/h₀)² ≤ ℓ_in^{0.001}` for `ℓ_in ≥ L₀(K₀, k)` (`ratio_sq_le`), the
hypothesis of `circLoc_numerics`.
-/

@[expose] public section

open Filter

namespace QD.M8Distances

/-- `K₀ L^{3·10⁻⁸}(1 + log L)^k ≤ L^{0.0005}` for large `L`. -/
lemma eventually_logpow_le_small (K₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, K₀ * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ k ≤ L ^ (0.0005 : ℝ) := by
  have hs : 0 < 1 / (10 ^ 4 * k) := by positivity
  have h1 := eventually_one_add_log_le hs
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 ^ 4 by norm_num)).eventually_ge_atTop K₀
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1, h2] with L hL h1 h2
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hp : (1 + Real.log L) ^ k ≤ L ^ (1 / 10 ^ 4 : ℝ) := by
    refine (Real.rpow_le_rpow hlog h1 hk.le).trans_eq ?_
    rw [← Real.rpow_mul hL0.le]
    congr 1
    field_simp
  have hp0 : 0 ≤ (1 + Real.log L) ^ k := Real.rpow_nonneg hlog _
  have hq0 : 0 ≤ L ^ (3 / 10 ^ 8 : ℝ) := Real.rpow_nonneg hL0.le _
  have h3 : L ^ (3 / 10 ^ 8 : ℝ) ≤ L ^ (1 / 10 ^ 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have e : L ^ (0.0005 : ℝ) = L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) *
      L ^ (2 / 10 ^ 4 : ℝ) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    norm_num
  have h4 : 1 ≤ L ^ (2 / 10 ^ 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h5 : 0 ≤ L ^ (1 / 10 ^ 4 : ℝ) := Real.rpow_nonneg hL0.le _
  rw [e]
  rcases le_total K₀ 0 with hK | hK
  · have : K₀ * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK hq0) hp0
    exact this.trans (by positivity)
  calc K₀ * L ^ (3 / 10 ^ 8 : ℝ) * (1 + Real.log L) ^ k ≤
        L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) := by gcongr
    _ = L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) * L ^ (1 / 10 ^ 4 : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr

end QD.M8Distances
