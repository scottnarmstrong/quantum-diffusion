module

public import QD.Defs.Model.Conductance

/-!
# Library: the walk matrix is measurable in the conductance field

`S_xy` (§1.2) is a finite sum of conductances.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.WalkMeasurable

lemma measurable_walk (x y : Site) : Measurable fun c : Cond => walk c x y := by
  have h : ∀ (z : Site) (j : Fin 3), Measurable fun c : Cond => c z j := fun z j =>
    (measurable_pi_apply j).comp (measurable_pi_apply z)
  unfold walk Cond.degree Cond.bond
  by_cases hxy : x = y
  · simp only [ite_eq_left hxy]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ => (h _ _).add (h _ _))
  · simp only [ite_eq_right hxy]
    refine Finset.measurable_sum _ fun j _ => Measurable.add ?_ ?_
    · exact Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const
    · exact Measurable.ite (MeasurableSet.const _) (h _ _) measurable_const

end QD.Lib.WalkMeasurable
