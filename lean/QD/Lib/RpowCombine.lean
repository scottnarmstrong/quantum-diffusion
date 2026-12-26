module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Combining real powers of a base `J ≥ 1`

Two elementary bounds used to collect error terms as powers of one length `J ≥ 1`: `J^p J^q ≤ J^s` for `p + q ≤ s`, and
`r^{-k} ≤ J^{-200k}` when `J^{200} ≤ r`.
-/

@[expose] public section

namespace QD.Lib.RpowCombine

/-- `J^p J^q ≤ J^s` for `J ≥ 1` and `p + q ≤ s`. -/
lemma rpow_mul_rpow_le {J p q s : ℝ} (hJ : 1 ≤ J) (h : p + q ≤ s) : J ^ p * J ^ q ≤ J ^ s := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hJ h

/-- `r^{-k} ≤ J^{-200k}` for `J ≥ 1` and `J^{200} ≤ r`. -/
lemma inv_pow_le_rpow {J r : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (k : ℕ) :
    (r ^ k)⁻¹ ≤ J ^ (-(200 * k : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  rw [Real.rpow_neg hJ0.le, Real.rpow_mul hJ0.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hJ0 _) _) (pow_le_pow_left₀ (Real.rpow_nonneg hJ0.le _) hr k)

end QD.Lib.RpowCombine
