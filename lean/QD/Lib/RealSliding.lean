module

public import QD.Defs.M11.Cube
public import QD.Lib.BranchRegularity.Branch
public import QD.Lib.SmoothForm

/-!
# Library: the transform of a real energy is the transform of (16.1)

proof of Lemma 17.3 and §16.1: at a real energy `E` in the bulk, the transform `T⁰` of (3.1) on a grid
is `Id + diag(υ - 𝟙)𝒬` with `υ = Im g/v_*(E)`.
-/

public section

open scoped Matrix

namespace QD.Lib.RealSliding

variable {Λ : Finset (Fin 3 → ℤ)}

/-- At a real energy with `v_*(E) > 0` the transform of (3.1) is (16.1) with `υ = Im g/v_*`, for any averaging
matrix. -/
lemma realT_eq_slidingTransform_of_pos (𝒬 : Matrix Λ Λ ℂ) {s E : ℝ} (hs : s < 1) (hv : 0 < vStarReal E) (g : Λ → ℂ) :
    realT 𝒬 s E g = slidingTransform 𝒬 (massRatio g (vStarReal E)) := by
  have he : vStarReal E = √(4 - E ^ 2) / 2 := by
    rw [vStarReal, QD.Lib.BranchRegularity.mscBoundary_im]
  rw [QD.Lib.Smooth.realT_eq 𝒬 hs (he ▸ hv) g, slidingTransform, ← he]
  simp only [massRatio, Complex.ofReal_sub, Complex.ofReal_one]

end QD.Lib.RealSliding
