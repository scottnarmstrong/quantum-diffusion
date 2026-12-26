module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.GaussianBasic

/-!
# Images and independent sums of finite Gaussian laws
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory

namespace QD.FollmerDrift

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C D : Matrix ι ι ℝ}

/-- The sum of independent centered Gaussian vectors has covariance `C + D`. -/
theorem gaussianPi_conv_gaussianPi (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Measure.conv (gaussianPi C hC) (gaussianPi D hD) = gaussianPi (C + D) (hC.add hD) := by
  apply eq_gaussianPi_of_charFun
  intro t
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, t i • ContinuousLinearMap.proj i
  have hL (x : ι → ℝ) : L x = x ⬝ᵥ t := by
    simp [L, dotProduct, mul_comm]
  calc
    _ = charFunDual (Measure.conv (gaussianPi C hC) (gaussianPi D hD)) L := by
      simp only [charFunDual_apply, hL]
    _ = _ := by
      rw [charFunDual_conv]
      simp only [charFunDual_apply, hL, charFun_gaussianPi hC, charFun_gaussianPi hD,
        ← Complex.exp_add, add_mulVec, dotProduct_add, Complex.ofReal_add]
      congr 1
      ring

end QD.FollmerDrift
