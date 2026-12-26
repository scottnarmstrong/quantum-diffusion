module

public import QD.Defs.M11.Response
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# A real test as a complex test
-/

@[expose] public section

open scoped ContDiff

namespace QD.Lib.TestOfReal

/-- A listed real test is a test function of Proposition 16.2. -/
lemma isTestFunctionWithin_ofReal {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall 0 K) (hd : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) :
    IsTestFunctionWithin K (fun x => (f x : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hf, ?_, fun k hk x => ?_⟩
  · have e : Function.support (fun x => (f x : ℂ)) = Function.support f := by
      ext x
      simp
    rw [tsupport, e]
    exact hs
  · have h := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := x) (n := ∞) hf.contDiffAt
      (i := k) (by exact_mod_cast le_top)
    exact h.le.trans (hd k hk x)

end QD.Lib.TestOfReal
