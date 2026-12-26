module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 22.3: power bookkeeping

proof of Proposition 22.2: constants are absorbed by a smaller power of `r` for `r` large
(`C r^{-a} ≤ r^{-b}` once `r^{a-b} ≥ C`), and powers compare by their exponents for `r ≥ 1`.
-/

@[expose] public section

namespace QD.Wide

/-- `C r^{-a} ≤ r^{-b}` once `C ≤ r^{a-b}`. -/
lemma mul_rpow_neg_le {C a b r : ℝ} (hr : 0 < r) (hC : C ≤ r ^ (a - b)) : C * r ^ (-a) ≤ r ^ (-b) := by
  calc C * r ^ (-a) ≤ r ^ (a - b) * r ^ (-a) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)
    _ = r ^ (-b) := by rw [← Real.rpow_add hr]; ring_nf

/-- `C ≤ r^e` for `r ≥ max 1 (C^{1/e})`, `e > 0`. -/
lemma le_rpow_of_ge {C e r : ℝ} (he : 0 < e) (hr : max 1 (max C 0 ^ e⁻¹) ≤ r) : C ≤ r ^ e := by
  have h0 : 0 ≤ max C 0 ^ e⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc C ≤ max C 0 := le_max_left _ _
    _ = (max C 0 ^ e⁻¹) ^ e := (Real.rpow_inv_rpow (le_max_right _ _) he.ne').symm
    _ ≤ r ^ e := Real.rpow_le_rpow h0 ((le_max_right _ _).trans hr) he.le

/-- Powers of `r ≥ 1` compare by their exponents. -/
lemma rpow_le_rpow_of_le {r a b : ℝ} (hr : 1 ≤ r) (hab : a ≤ b) : r ^ a ≤ r ^ b :=
  Real.rpow_le_rpow_of_exponent_le hr hab

end QD.Wide
