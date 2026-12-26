module

public import QD.Defs.M8.Setup

/-!
# Library: the lengths of the setup of §13 (§13.1)
-/

public section

namespace QD.Lib.M8Lengths

variable {M : ℕ}

/-- The lengths of the setup: `M^{9·10⁻¹⁰} ≤ ℓ_in ≤ ℓ` and `1 ≤ ℓ`. -/
lemma ellIn_bounds {b₁ b₂ cbox Θ ℓ : ℝ} (hM : 1 ≤ M) (h : M8.IsSetup M b₁ b₂ cbox Θ ℓ) :
    (M : ℝ) ^ (9 / 10 * (10 : ℝ) ^ (-9 : ℤ)) ≤ M8.ellIn M Θ ∧ M8.ellIn M Θ ≤ ℓ ∧ 1 ≤ ℓ := by
  obtain ⟨hb1, -, -, hΘ, hℓ, -⟩ := h
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hMr (by norm_num)).trans hΘ
  have hΘℓ : Θ ≤ ℓ := by
    refine le_trans ?_ hℓ
    conv_lhs => rw [← Real.rpow_one Θ]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by linarith)
  have he : (0 : ℝ) ≤ (10 : ℝ) ^ (-9 : ℤ) := by positivity
  have he1 : (10 : ℝ) ^ (-9 : ℤ) ≤ 9 / 10 := by norm_num
  refine ⟨?_, le_trans ?_ hΘℓ, hΘ1.trans hΘℓ⟩
  · rw [M8.ellIn]
    split_ifs
    · rw [Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ he
      convert hΘ using 2
      norm_num
    · exact Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  · rw [M8.ellIn]
    split_ifs
    · conv_rhs => rw [← Real.rpow_one Θ]
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (he1.trans (by norm_num))
    · refine (Real.rpow_le_rpow_of_exponent_le hMr ?_).trans hΘ
      norm_num

end QD.Lib.M8Lengths
