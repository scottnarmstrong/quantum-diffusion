module

public import QD.Defs.Observables.Laws
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy's continuity theorem along a countably generated filter

proof of Theorem 1 ("Lévy's continuity theorem gives clause (ii)"): pointwise convergence of the
characteristic functions of probability measures on `ℝ³` gives `TendstoWeakly` (Mathlib's
`ProbabilityMeasure.tendsto_of_tendsto_charFun` along every sequence).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction

namespace QD.Lib.RandomTwo

/-- **Lévy's continuity theorem**, in the form `TendstoWeakly`, along a countably generated filter. -/
theorem tendstoWeakly_of_charFun {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ν : ι → Measure R3}
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {ν₀ : Measure R3} [IsProbabilityMeasure ν₀]
    (h : ∀ q : R3, Tendsto (fun i => charFun (ν i) q) l (𝓝 (charFun ν₀ q))) : TendstoWeakly ν l ν₀ := by
  rintro f hf ⟨C, hC⟩
  set F : BoundedContinuousFunction R3 ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun x y => by
    change dist (f x) (f y) ≤ 2 * C
    rw [Real.dist_eq]
    have := abs_sub (f x) (f y)
    linarith [hC x, hC y]
  refine tendsto_of_seq_tendsto fun x hx => ?_
  set μs : ℕ → ProbabilityMeasure R3 := fun n => ⟨ν (x n), hν _⟩
  have hlevy : Tendsto μs atTop (𝓝 ⟨ν₀, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun q => (h q).comp hx
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlevy F

end QD.Lib.RandomTwo
