module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Lemma 14.18: bookkeeping of powers of `J`

Every size in the tails argument is bounded by a power `J^e`; products add the exponents, sums cost one more power (`J ≥ 2`),
and constants are at most `J`. The final comparisons are then linear inequalities between exponents.
-/

@[expose] public section

namespace QD.M9Tails

variable {J x y a b c : ℝ}

lemma jp_mul (hJ : 0 < J) (hx : x ≤ J ^ a) (hy : y ≤ J ^ b) (hx0 : 0 ≤ x) : x * y ≤ J ^ (a + b) := by
  rw [Real.rpow_add hJ]
  rcases le_or_gt 0 y with hy0 | hy0
  · exact mul_le_mul hx hy hy0 (Real.rpow_nonneg hJ.le _)
  · exact (mul_nonpos_of_nonneg_of_nonpos hx0 hy0.le).trans
      (mul_nonneg (Real.rpow_nonneg hJ.le _) (Real.rpow_nonneg hJ.le _))

lemma jp_mono (hJ : 1 ≤ J) (hx : x ≤ J ^ a) (hab : a ≤ b) : x ≤ J ^ b :=
  hx.trans (Real.rpow_le_rpow_of_exponent_le hJ hab)

lemma jp_pow (hJ : 0 < J) (hx : x ≤ J ^ a) (hx0 : 0 ≤ x) (k : ℕ) : x ^ k ≤ J ^ (k * a) := by
  rw [mul_comm, Real.rpow_mul_natCast hJ.le]
  exact pow_le_pow_left₀ hx0 hx k

end QD.M9Tails
