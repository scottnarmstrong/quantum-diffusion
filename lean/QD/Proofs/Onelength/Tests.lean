module

public import QD.Defs.M11.Response
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support

/-!
# Proposition 3.5: a fixed test is admissible for large `J`

Source: ("fixed tests are admissible for large `J`"): a smooth compactly supported `f` satisfies
`QD.IsTestFunctionWithin K f` for every large `K`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Onelength

/-- **A fixed test is admissible for every large `K`.** -/
lemma exists_isTestFunctionWithin {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ K : ℝ, ∀ K' : ℝ, K ≤ K' → IsTestFunctionWithin K' f := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hd : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C := fun k =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hs.iteratedFDeriv k)
  choose C hC using hd
  refine ⟨max R (∑ k ∈ Finset.range 13, |C k|), fun K' hK' => ⟨hf, hR.trans ?_, fun k hk x => ?_⟩⟩
  · exact Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hK')
  · refine (hC k x).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ ((le_max_right _ _).trans hK')
    exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end QD.Onelength
