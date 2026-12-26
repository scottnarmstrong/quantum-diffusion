/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QD.Proofs.GaussianIsoperimetry.OUComposition

/-!
# The nonlinear OU commutation identity

The backward generator cancels the componentwise OU evolution, leaving the
negative Hessian contraction. The Hessian is evaluated at the smoothed vector.
All differentiation and domination hypotheses are supplied by the concrete
bounded smooth inputs and the compact probability subbox.

Adapted from `Critical2DKPZ/Ehrhard/OUNonlinearCommutation.lean` in
https://github.com/scottnarmstrong/Critical2DKPZ.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open QD.GaussianIsoperimetry.Gaussian (coordinateDerivative)

namespace QD.GaussianIsoperimetry

/-- The carré-du-champ contraction for a finite family of smoothed inputs. -/
def ouHessianContraction {n k : ℕ} (Ψ : (Fin k → ℝ) → ℝ)
    (f : Fin k → (Fin n → ℝ) → ℝ) (t : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ l, coordinateDerivative (coordinateDerivative Ψ i) l (ouFamily f (t, y)) *
    ∑ j, coordinateDerivative (fun z => ouAverage (f i) z t) j y *
      coordinateDerivative (fun z => ouAverage (f l) z t) j y

end QD.GaussianIsoperimetry

end
