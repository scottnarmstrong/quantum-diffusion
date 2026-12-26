module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Library: the derivative of the standard Gaussian density

`φ'(x) = -x φ(x)`. Moved unchanged (`private` dropped) from the proof of `HermiteOrthogonality`
(`QD/Proofs/HermiteOrthogonality.lean`), for the proof of `GaussianIsoperimetry`.
-/

public section

open ProbabilityTheory

namespace QD.Lib.GaussianPdfDeriv

theorem hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    have h0 := ((hasDerivAt_pow 2 x).neg).div_const 2
    simp only [sub_zero, NNReal.coe_one, mul_one]
    exact h0.congr_deriv (by push_cast; ring)
  rw [gaussianPDFReal_def]
  exact (h.exp.const_mul _).congr_deriv (by ring)

end QD.Lib.GaussianPdfDeriv
