module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Library: a family close to a number of size at most one has sup norm at most two
-/

@[expose] public section

namespace QD.Lib.NormNearOne

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Close to `m` with `‖m‖ ≤ 1` and `ε ≤ 1`: `‖g‖ ≤ 2`. -/
lemma norm_le_two {m : ℂ} (hm : ‖m‖ ≤ 1) {ε : ℝ} (hε : ε ≤ 1) (g : Λ → ℂ) (hg : ∀ x, ‖g x - m‖ ≤ ε) : ‖g‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun x => ?_
  have := norm_le_norm_add_norm_sub' (g x) m
  linarith [hg x]

end QD.Lib.NormNearOne
