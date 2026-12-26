module

public import QD.Defs.M5.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Text claim `M5BallClaim` ((9.29): small ball for a circular Gaussian vector): the exact statement

Source: §9.7.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.M5BallClaim

/-- **Text claim `M5BallClaim`** ((9.29)), §9.7.

Clause map (paper clause; Lean form; difference and reason):

* "If a centered circular complex Gaussian vector `w` has at least `q ≥ 1` covariance eigenvalues at least `σ_g² > 0`": the law
  `QD.circGaussianLaw Cov` on `ι → ℂ` (finite `ι`) with `Cov` positive semidefinite (its side condition), `1 ≤ q`,
  `0 < σ_g`, `q ≤ QD.eigCountAtLeast Cov σ_g²`.
* "then for `ε > 0`, `P[‖w‖ ≤ ε] ≤ (πσ_g²)^{-q} π^q ε^{2q}/q! ≤ (eε²/(qσ_g²))^q`": `‖w‖` is the Euclidean norm
  `√(∑ᵢ |wᵢ|²)` (the default norm on `ι → ℂ` is the sup norm, not the paper's); both inequalities, as measures of the closed
  ball.

Satisfiable and not vacuous: `Cov = Id` on one coordinate, `q = 1`, `σ_g = 1`.

Uses: Proposition 9.2 (the two uses "twice").

Words of the paper: project onto these eigenvectors and multiply the maximum density by the volume of the complex ball. -/
def Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Cov : Matrix ι ι ℂ), Cov.PosSemidef →
    ∀ (q : ℕ) (σg ε : ℝ), 1 ≤ q → 0 < σg → q ≤ eigCountAtLeast Cov (σg ^ 2) → 0 < ε →
      circGaussianLaw Cov {w | √(∑ i, ‖w i‖ ^ 2) ≤ ε} ≤
          ENNReal.ofReal ((Real.pi * σg ^ 2) ^ (-(q : ℤ)) * (Real.pi ^ q * ε ^ (2 * q) / q.factorial)) ∧
        (Real.pi * σg ^ 2) ^ (-(q : ℤ)) * (Real.pi ^ q * ε ^ (2 * q) / q.factorial) ≤
          (Real.exp 1 * ε ^ 2 / (q * σg ^ 2)) ^ q

end QD.M5BallClaim
