module

public import QD.Defs.Model.Conductance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Library: under (C3) every conductance is at most `1/2`
-/

public section

namespace QD.Lib.CondHalf

variable {c : Cond}

lemma cond_le_half (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (x : Site) (j : Fin 3) :
    c x j ≤ 1 / 2 := by
  refine le_trans ?_ (hdeg x)
  unfold Cond.degree
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => add_nonneg (hc x j) (hc (x - coordVec j) j))
    (Finset.mem_univ j))
  linarith [hc (x - coordVec j) j]

end QD.Lib.CondHalf
