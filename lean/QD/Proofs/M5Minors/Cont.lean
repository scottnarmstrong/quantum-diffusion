module

public import QD.Proofs.M5Minors.Linear
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Continuity of `ς`
-/

@[expose] public section

open scoped Matrix ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace QD.M5Minors

open QD.Lib.VarsigmaCont

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma measurable_vs_rpow {X : Type*} [MeasurableSpace X] (A : X → Matrix m n ℂ) (hA : ∀ i j, Measurable fun x => A x i j)
    (a : ℝ) : Measurable fun x => ENNReal.ofReal (varsigma (A x) ^ a) := by
  have h : Measurable fun x => fun i j => A x i j := Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j
  have h2 : Measurable fun Z : m → n → ℂ => varsigma (Matrix.of Z) :=
    (continuous_vs.comp (continuous_id : Continuous fun Z : m → n → ℂ => Z)).measurable
  exact ((h2.comp h).pow_const a).ennreal_ofReal

end QD.M5Minors
