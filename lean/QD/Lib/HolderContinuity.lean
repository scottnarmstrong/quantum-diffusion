module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Library: a Hölder bound with a positive exponent gives continuity on the set

`‖F a - F b‖ ≤ K |a - b|^α` for `a, b ∈ I` and `α > 0` makes `F : ℝ → V` continuous on `I`, for any seminormed group `V`.
Written for Proposition 21.1 (the coefficient pair of Proposition 17.2 is Hölder on the interval, §17, so the
integrand of (21.1) is measurable); Proposition 22.3 needs the same fact (RACE RULE).
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.HolderContinuity

/-- **Hölder implies continuous**: `‖F a - F b‖ ≤ K |a - b|^α` on `I` with `0 < α` gives `ContinuousOn F I`. -/
lemma continuousOn_of_norm_sub_le_rpow {V : Type*} [SeminormedAddCommGroup V] {I : Set ℝ} {F : ℝ → V} {K α : ℝ}
    (hα : 0 < α) (h : ∀ a ∈ I, ∀ b ∈ I, ‖F a - F b‖ ≤ K * |a - b| ^ α) : ContinuousOn F I := by
  intro x hx
  have hg : Tendsto (fun a : ℝ => K * |a - x| ^ α) (𝓝 x) (𝓝 (K * |x - x| ^ α)) := by
    refine tendsto_const_nhds.mul ?_
    exact ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr hα.le).tendsto x
  rw [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at hg
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hg.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact h a ha x hx

end QD.Lib.HolderContinuity
