module

public import QD.Lib.BlockRunTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Lemma 10.10: the constants of the two runs

`deriv_trans_bound`: the derivative of the transition `ψ` is bounded (it is continuous and vanishes off `[1/32, 1/16]`).
`rate_le`: a bound `2exp(-(v²/((k/M)(1 + 2b)(1 + log M)))/2)` of `scalar_maximal` is at most `2exp(-cM/(1 + log M))` for
`c ≤ v²/(2k(1 + 2b))`.
-/

@[expose] public section

namespace QD.M6Pole

open QD.Lib.BlockRun

/-- The derivative of the transition is bounded by a positive constant. -/
lemma deriv_trans_bound : ∃ K : ℝ, 0 < K ∧ ∀ r, |deriv trans r| ≤ K := by
  have hs : HasCompactSupport (deriv trans) := HasCompactSupport.intro (isCompact_Icc (a := (1 / 32 : ℝ)) (b := 1 / 16))
    fun r hr => deriv_trans_eq_zero (by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
      exact hr)
  obtain ⟨C, hC⟩ := contDiff_deriv_trans.continuous.bounded_above_of_compact_support hs
  refine ⟨|C| + 1, by positivity, fun r => ?_⟩
  have h := hC r
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self C]

/-- The exponential bound of a run in the form `C exp(-cM/(1 + log M))`. -/
lemma rate_le {v k b Mr c A : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hM : 0 < Mr) (hlog : 0 < 1 + Real.log Mr)
    (hA : A = k / Mr * ((1 + 2 * b) * (1 + Real.log Mr))) (hc : c ≤ v ^ 2 / (2 * k * (1 + 2 * b))) :
    2 * Real.exp (-(v ^ 2 / A) / 2) ≤ 2 * Real.exp (-(c * Mr / (1 + Real.log Mr))) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  have hb1 : 0 < 1 + 2 * b := by linarith
  have e : v ^ 2 / A / 2 = v ^ 2 / (2 * k * (1 + 2 * b)) * (Mr / (1 + Real.log Mr)) := by
    rw [hA]
    field_simp
  have e2 : c * Mr / (1 + Real.log Mr) = c * (Mr / (1 + Real.log Mr)) := by ring
  rw [neg_div, e, e2, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hc (div_nonneg hM.le hlog.le)

end QD.M6Pole
