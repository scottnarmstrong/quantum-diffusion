module

public import UnboundedSpectral.Defs.Examples
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The hypotheses of the spectral statements are satisfiable

For each statement of `UnboundedSpectral/Statements`, a concrete object satisfying its hypotheses (the zero operator
`zeroOp` on `ℂ` and its calculus `zeroCalc` of `UnboundedSpectral/Defs/Examples.lean`, the zero measure), so that no
statement is true because its hypotheses are empty. The conclusions are not proved here.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open UnboundedSpectral UnboundedSpectral.Examples

namespace UnboundedSpectral.StatementExamples

/-- `SpectralMeasureExists`, `SpectralMeasureUnique`, `SelfAdjointResolvent`, `BorelCalculusExists`, `SpectralSupport`:
a self-adjoint operator. -/
example : IsSelfAdjoint zeroOp := zeroOp_isSelfAdjoint

/-- `BorelCalculusUnique`, `BorelCalculusAlgebra`, `BorelCalculusConvergence`, `BorelCalculusMeasures`, `UnitaryGroup`,
`BorelCalculusFourier`, `PurelyACCriterion`, `StoneFormula`, `PurelyACOfBoundedResolvent`, `MultiplicityEquivalence`:
a Borel calculus. -/
example : IsBorelCalculus zeroOp zeroCalc :=
  ⟨zeroOp_isSelfAdjoint, fun ψ => ⟨_, zeroOp_isSpectralMeasure ψ, fun f _ _ => zeroCalc_inner f ψ⟩⟩

/-- `StoneFormula`, `PurelyACOfBoundedResolvent`: a resolvent family. -/
example : IsResolventFamily zeroOp (fun z => -(z⁻¹ • ContinuousLinearMap.id ℂ ℂ)) := fun z hz =>
  zeroOp_isResolvent (fun h => hz (by simp [h]))

/-- `SpectralSupport`: a real point of the resolvent set. -/
example : ((1 : ℝ) : ℂ) ∈ resolventSet zeroOp := ⟨_, zeroOp_isResolvent (by norm_num)⟩

/-- `EssSelfAdjointCriterion`, `SymmetricClosure`: a densely defined symmetric operator. -/
example : Dense (zeroOp.domain : Set ℂ) ∧ zeroOp.IsFormalAdjoint zeroOp :=
  ⟨zeroOp_isSelfAdjoint.dense_domain, fun x y => by simp [zeroOp_apply]⟩

/-- `PurelyACCriterion`, `PurelyACOfBoundedResolvent`, `MultiplicityEquivalence`: a total set (all of `ℂ`, or the
one-point family `1`, indexed by the countable `Unit`) and an interval in which the spectrum is purely a.c. -/
example : Dense (Submodule.span ℂ (Set.univ : Set ℂ) : Set ℂ) ∧
    Dense (Submodule.span ℂ (Set.range fun _ : Unit => (1 : ℂ)) : Set ℂ) ∧
    IsPurelyACOn zeroCalc (Icc 1 2) := by
  refine ⟨by simp, ?_, ?_⟩
  · have : Submodule.span ℂ (Set.range fun _ : Unit => (1 : ℂ)) = ⊤ := by
      rw [Set.range_const, Submodule.span_singleton_eq_top_iff]
      exact fun v => ⟨v, by simp⟩
    rw [this]
    simp
  · intro N hN _ _
    have h0 : (0 : ℝ) ∉ N := fun h => by
      have := (hN h).1
      norm_num at this
    simp [zeroCalc, h0]

/-- `StieltjesInversion`: the zero measure, whose boundary values `0` converge uniformly. -/
example (a b : ℝ) :
    TendstoUniformlyOn
      (fun (η : ℝ) (x : ℝ) =>
        (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂(0 : Measure ℝ)).im / Real.pi)
      (fun _ => 0) (𝓝[>] 0) (Icc a b) := by
  simp only [integral_zero_measure, Complex.zero_im, zero_div]
  exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const _

end UnboundedSpectral.StatementExamples
