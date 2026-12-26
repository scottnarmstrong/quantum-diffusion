module

public import QD.Proofs.Increments.Scale
public import QD.Defs.M7.ContinuationIto
public import QD.Lib.CellAverage
public import QD.Lib.Direction
public import QD.Lib.ModDirection
public import QD.Lib.ContinuationInverses

/-!
# The setting of proposition 7.1: times, parameters and the grid (§7.1, proof of Proposition 7.1)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.Increments

open QD.Lib.TransformLine

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_mscBoundary {E : ℝ} (hE : |E| < 2) : ‖mscBoundary E‖ = 1 := by
  have h1 : 0 ≤ 4 - E ^ 2 := by
    have := abs_lt.1 hE
    nlinarith
  have h2 : Complex.normSq (mscBoundary E) = 1 := by
    have h3 := Real.mul_self_sqrt h1
    have hre : (mscBoundary E).re = -(E / 2) := by simp [mscBoundary]
    have him : (mscBoundary E).im = √(4 - E ^ 2) / 2 := by
      simp [mscBoundary]
      ring
    rw [Complex.normSq_apply, hre, him]
    linear_combination (1 / 4 : ℝ) * h3
  rw [Complex.norm_def, h2, Real.sqrt_one]

end QD.Increments
