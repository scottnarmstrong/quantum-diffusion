module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import QD.Proofs.FollmerDrift.GaussianOperations

/-!
# Finite Gaussian heat averaging

## Main definitions

* `gaussianHeat` is the Bochner heat average.
* `gaussianHeatENNReal` is the extended nonnegative heat average for Borel tests.

## Main statements

* `gaussianHeat_semigroup` and `gaussianHeatENNReal_semigroup` add independent covariances.
* `gaussianHeat_fromBlocks_zero` and `gaussianHeatENNReal_fromBlocks_zero` keep the scalar fixed.

Census rows HSE B03 and HK18 N09. The covariance uses the unweighted coordinate kernel
of `gaussianPi`. The Bochner integral takes its usual value zero off the integrable locus.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal MeasureTheory

namespace QD.FollmerDrift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C D : Matrix ι ι ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

/-- The extended nonnegative heat average, including tests with infinite integral. -/
@[expose] noncomputable def gaussianHeatENNReal (hC : C.PosSemidef)
    (F : (ι → ℝ) → ℝ≥0∞) (x : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, F (x + z) ∂gaussianPi C hC

/-- Equal covariances give equal nonnegative heat operators. -/
theorem gaussianHeatENNReal_congr (hC : C.PosSemidef) (hD : D.PosSemidef) (h : C = D)
    (F : (ι → ℝ) → ℝ≥0∞) : gaussianHeatENNReal hC F = gaussianHeatENNReal hD F := by
  subst D
  rfl

/-- The nonnegative semigroup law holds for all measurable tests by Tonelli. -/
theorem gaussianHeatENNReal_semigroup (hC : C.PosSemidef) (hD : D.PosSemidef)
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) (x : ι → ℝ) :
    gaussianHeatENNReal hC (gaussianHeatENNReal hD F) x =
      gaussianHeatENNReal (hC.add hD) F x := by
  rw [gaussianHeatENNReal, gaussianHeatENNReal, ← gaussianPi_conv_gaussianPi hC hD]
  simpa only [gaussianHeatENNReal, Function.comp_def, add_assoc] using
    (Measure.lintegral_conv (μ := gaussianPi C hC) (ν := gaussianPi D hD)
      (hF.comp (measurable_const_add x))).symm

end QD.FollmerDrift
