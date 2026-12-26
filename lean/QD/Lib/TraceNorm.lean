module

public import QD.Lib.Walk

/-!
# Library: the normalized trace is at most the operator norm

For a complex matrix on any finite index type, `|tr A| ≤ #n ‖A‖` and `|(#n)⁻¹ tr A| ≤ ‖A‖`, from the bound of each entry by the
norm (proof of Proposition 15.3, the trace error of a block is at most its norm error).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace QD.Lib.TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace is at most the dimension times the operator norm. -/
lemma norm_trace_le_card_mul (A : Matrix n n ℂ) : ‖A.trace‖ ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => QD.Lib.Walk.norm_entry_le_norm A i i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The trace divided by the dimension is at most the operator norm (also for the empty index type, where it vanishes). -/
lemma norm_inv_card_mul_trace_le (A : Matrix n n ℂ) : ‖(Fintype.card n : ℂ)⁻¹ * A.trace‖ ≤ ‖A‖ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | h0
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact norm_nonneg _
  rw [inv_mul_le_iff₀ (by exact_mod_cast h0)]
  exact norm_trace_le_card_mul A

end QD.Lib.TraceNorm
