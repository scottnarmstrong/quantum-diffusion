module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.Compact

/-!
# Library: the transition from `1/32` to `1/16` (proof of Lemma 10.9)

"Reaching `1/16` requires a martingale oscillation of at least `1/32` since the last crossing of `1/32`": the crossing is read
through a smooth nondecreasing transition `ψ` of the ratio, equal to `0` up to `1/32` and to `1` from `1/16` on. Itô's formula
for `ψ` of the ratio then starts at the deterministic time zero.
-/

public section

namespace QD.Lib.BlockRun

/-- The transition `ψ(r) = smoothTransition(32 r - 1)`. -/
@[expose] noncomputable def trans (r : ℝ) : ℝ := Real.smoothTransition (32 * r - 1)

lemma contDiff_trans {n : ℕ∞} : ContDiff ℝ n trans :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma differentiable_trans : Differentiable ℝ trans :=
  (contDiff_trans (n := 1)).differentiable (by norm_num)

lemma contDiff_deriv_trans : ContDiff ℝ 1 (deriv trans) :=
  (contDiff_trans (n := 2)).iterate_deriv' 1 1

lemma differentiable_deriv_trans : Differentiable ℝ (deriv trans) :=
  contDiff_deriv_trans.differentiable (by norm_num)

lemma continuous_deriv_deriv_trans : Continuous (deriv (deriv trans)) :=
  ((contDiff_trans (n := 2)).iterate_deriv' 0 2).continuous

lemma trans_of_le {r : ℝ} (hr : r ≤ 1 / 32) : trans r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma trans_of_ge {r : ℝ} (hr : 1 / 16 ≤ r) : trans r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma monotone_trans : Monotone trans := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

lemma deriv_trans_nonneg (r : ℝ) : 0 ≤ deriv trans r :=
  monotone_trans.deriv_nonneg

/-- Outside `[1/32, 1/16]` the transition is locally constant. -/
lemma eventuallyEq_trans {r : ℝ} (hr : r < 1 / 32 ∨ 1 / 16 < r) :
    ∃ a : ℝ, trans =ᶠ[nhds r] fun _ => a := by
  rcases hr with h | h
  · exact ⟨0, (eventually_lt_nhds h).mono fun r' h' => trans_of_le h'.le⟩
  · exact ⟨1, (eventually_gt_nhds h).mono fun r' h' => trans_of_ge h'.le⟩

lemma deriv_trans_eq_zero {r : ℝ} (hr : r < 1 / 32 ∨ 1 / 16 < r) : deriv trans r = 0 := by
  obtain ⟨a, ha⟩ := eventuallyEq_trans hr
  rw [ha.deriv_eq, deriv_const]

lemma deriv_deriv_trans_eq_zero {r : ℝ} (hr : r < 1 / 32 ∨ 1 / 16 < r) : deriv (deriv trans) r = 0 := by
  have h : deriv trans =ᶠ[nhds r] fun _ => (0 : ℝ) := by
    rcases hr with h | h
    · exact (eventually_lt_nhds h).mono fun r' h' => deriv_trans_eq_zero (Or.inl h')
    · exact (eventually_gt_nhds h).mono fun r' h' => deriv_trans_eq_zero (Or.inr h')
  rw [h.deriv_eq, deriv_const]

/-- The second derivative is bounded. -/
lemma exists_bound_deriv_deriv_trans : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv (deriv trans) r| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 32 : ℝ)) (b := 1 / 16)).exists_bound_of_continuousOn
    continuous_deriv_deriv_trans.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun r => ?_⟩
  by_cases h : r ∈ Set.Icc (1 / 32 : ℝ) (1 / 16)
  · exact (hK r h).trans (le_max_left _ _)
  · have h' : r < 1 / 32 ∨ 1 / 16 < r := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact h
    rw [deriv_deriv_trans_eq_zero h', abs_zero]
    exact le_max_right _ _

end QD.Lib.BlockRun
