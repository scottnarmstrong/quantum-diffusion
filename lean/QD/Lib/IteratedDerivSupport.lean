module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Support

/-!
# Iterated derivatives vanish outside the support
-/

@[expose] public section

open scoped Topology

namespace QD.Lib.IteratedDerivSupport

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every iterated derivative of `f` vanishes outside the topological support of `f`. -/
lemma iteratedDeriv_eq_zero_of_notMem_tsupport {f : 𝕜 → F} {x : 𝕜} (h : x ∉ tsupport f) (n : ℕ) :
    iteratedDeriv n f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => (0 : F) := notMem_tsupport_iff_eventuallyEq.1 h
  rw [e.iteratedDeriv_eq, iteratedDeriv_const]
  split_ifs <;> rfl

end QD.Lib.IteratedDerivSupport
