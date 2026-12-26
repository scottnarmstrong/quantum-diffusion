module

public import QD.Defs.M2.Directions

/-!
# A family of independent Brownian motions exists, with everywhere continuous paths, next to any given random element
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.BrownianFamilyExists

/-- **Existence of Brownian motion** (Wiener), for a countable family of independent standard real Brownian motions, Brownian for a
filtration whose time-zero σ-algebra carries a random element `X` of a prescribed law `μ` (in the paper: the conductance field
`𝐜`, independent of the Brownian paths).

Source: Karatzas–Shreve, Thm. 2.2.8 (Kolmogorov–Čentsov) and Cor. 2.2.10 (existence of Brownian motion), Prop. 2.1.13 (Brownian
for the augmented natural filtration); products of countably many probability spaces (Kolmogorov's extension theorem, Mathlib's
`Measure.infinitePi`). Mathlib at the pin has the predicate `IsBrownianReal` but no existence theorem (open question 5).

Clause map (textbook clause; Lean form; difference and reason):
* "for every countable index set": `∀ (κ : Type) [Countable κ]` (the lattice directions `QD.LatticeDirection M` are countable).
  Countable suffices for every use; it is also true for arbitrary `κ`.
* "independent of a given random element with law `μ`": `∀ (α : Type) [MeasurableSpace α] (μ), IsProbabilityMeasure μ → ∃ … X`,
  with `Measurable[ℱ 0] X` and `P.map X = μ`. Independence of `W` and `X` follows from the last clause of `IsBrownianFamily`
  (increments after `0` independent of `ℱ 0`) and `W i 0 = 0`.
* "a probability space, a filtration, and a family of standard real Brownian motions, independent, Brownian for the filtration":
  `∃ Ω mΩ P ℱ W, IsBrownianFamily P ℱ W` (predicate: probability measure, each `W i` is `IsBrownianReal`, joint
  independence, adapted, increments after `t` jointly independent of `ℱ t`).
* "with continuous paths starting at `0`": `∀ i ω, W i 0 ω = 0 ∧ Continuous (W · ω)`, everywhere, not only almost surely. Stronger
  than `IsBrownianReal` gives; it makes `W` progressive without completing the filtration, which `QD.FollmerDrift.Stmt`
  and the stopping-time arguments of the paper use.
* `Ω : Type` (universe `0`), as every use.

Uses: §3.1 ("All cubes use one family of Brownian paths on the lattice"); §6.1 ("the `W_ι` are
independent standard real Brownian motions, independent of `𝐜`") ("We require `W` to be Brownian with respect to this
filtration"); §7.1; §10.3; the model `H` as the time-one matrix of the lattice family ("Coupling with the lattice `H`"); every
statement of §§6-14, 18 that hypothesizes `IsBrownianFamily` (this statement makes those
hypotheses satisfiable beyond the degenerate example `M = 0` of `QD/Defs/M2/Examples.lean`). -/
def Stmt : Prop :=
  ∀ (κ : Type) [Countable κ] (α : Type) [MeasurableSpace α] (μ : Measure α), IsProbabilityMeasure μ →
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (X : Ω → α),
      IsBrownianFamily P ℱ W ∧ (∀ i ω, W i 0 ω = 0 ∧ Continuous fun t => W i t ω) ∧
        Measurable[ℱ 0] X ∧ P.map X = μ

/-- The hypotheses are satisfiable: a Dirac law on any measurable space. -/
example (α : Type) [MeasurableSpace α] (a : α) : IsProbabilityMeasure (Measure.dirac a) := inferInstance

/-- The conclusion is consistent: with no directions, the one-point space carries a Brownian family, with continuous paths
starting at zero, and a constant random element of law `δ_a` measurable at time zero. -/
example (α : Type) [MeasurableSpace α] (a : α) :
    IsBrownianFamily (Measure.dirac ()) (⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))
        (fun (_ : Empty) (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) ∧
      (∀ (i : Empty) (ω : Unit), (fun (_ : Empty) (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) i 0 ω = 0 ∧
        Continuous fun t => (fun (_ : Empty) (_ : ℝ≥0) (_ : Unit) => (0 : ℝ)) i t ω) ∧
      Measurable[(⊥ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)) 0] (fun _ : Unit => a) ∧
      (Measure.dirac ()).map (fun _ : Unit => a) = Measure.dirac a := by
  refine ⟨⟨inferInstance, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i, fun t => indep_bot_right _⟩,
    fun i => isEmptyElim i, measurable_const, by simp⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  simp [Finset.eq_empty_of_isEmpty S]

end QD.BrownianFamilyExists
