module

public import QD.Lib.Eigenbasis

/-!
# Library: the operator norm from a bound on the lengths of the images
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}

/-- A bound `‖Y v‖ ≤ c ‖v‖` bounds the operator norm. -/
lemma norm_le_of_nv {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, nv (Y *ᵥ v) ≤ c * nv v) : ‖Y‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun x => h x.ofLp

end QD.Lib
