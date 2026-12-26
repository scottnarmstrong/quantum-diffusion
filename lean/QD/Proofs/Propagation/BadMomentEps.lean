module

public import QD.Proofs.Propagation.Consts

/-!
# Proposition 11.1, Step 2: `ε₃ ≤ 1`

Source: ("Choose `ε₂` small and `J` large so that `ε₃ ≤ 1`"), for `ε₃ = C₂₀₀(ε₂^{1/200} + h₀⁻¹)` of
`M3MomentconsClaim` (§7.6). It suffices that `ε₂ ≤ (2C₂₀₀)^{-200}` and `h₀ ≥ 2C₂₀₀`
(`eps3_le_one`). On a doubling interval `h₀ = h(s_a) ≥ h(s_J) ≥ J/2`, so `J ≥ 4C₂₀₀` suffices for the second
(`eps3_le_one_of_J`). `mcC200 hy B` is the `C₂₀₀` of `M3MomentconsClaim` at `C₀ = 1` (the one of `mcEps`).
-/

@[expose] public section

namespace QD.Propagation

/-- `ε₂^{1/200} ≤ (2C)⁻¹` from `ε₂ ≤ (2C)^{-200}`. -/
lemma rpow_inv200_le {C ε₂ : ℝ} (hC : 0 < C) (hε : 0 ≤ ε₂) (hε2 : ε₂ ≤ (2 * C) ^ (-200 : ℝ)) :
    ε₂ ^ (1 / 200 : ℝ) ≤ (2 * C)⁻¹ := by
  have h1 := Real.rpow_le_rpow hε hε2 (show (0 : ℝ) ≤ 1 / 200 by norm_num)
  rwa [← Real.rpow_mul (by positivity), show (-200 : ℝ) * (1 / 200) = -1 by norm_num, Real.rpow_neg_one] at h1

/-- **`ε₃ ≤ 1`** from `ε₂ ≤ (2C₂₀₀)^{-200}` and `h₀ ≥ 2C₂₀₀`. -/
lemma eps3_le_one {C ε₂ h₀ : ℝ} (hC : 0 < C) (hε : 0 ≤ ε₂) (hε2 : ε₂ ≤ (2 * C) ^ (-200 : ℝ)) (hh : 2 * C ≤ h₀) :
    C * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) ≤ 1 := by
  have h1 := rpow_inv200_le hC hε hε2
  have h2 : h₀⁻¹ ≤ (2 * C)⁻¹ := inv_anti₀ (by positivity) hh
  have h3 : C * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) ≤ C * ((2 * C)⁻¹ + (2 * C)⁻¹) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
  have e : C * ((2 * C)⁻¹ + (2 * C)⁻¹) = 1 := by field_simp; ring
  linarith only [h3, e]

/-- **`ε₃ ≤ 1` on a doubling interval**, from `ε₂ ≤ (2C₂₀₀)^{-200}`, `J ≥ 4C₂₀₀` and `h₀ ≥ J/2`. -/
lemma eps3_le_one_of_J {C ε₂ h₀ J : ℝ} (hC : 0 < C) (hε : 0 ≤ ε₂) (hε2 : ε₂ ≤ (2 * C) ^ (-200 : ℝ))
    (hJ : 4 * C ≤ J) (hh : J / 2 ≤ h₀) : C * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) ≤ 1 :=
  eps3_le_one hC hε hε2 (by linarith only [hJ, hh])

end QD.Propagation
