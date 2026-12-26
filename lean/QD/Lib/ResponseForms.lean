module

public import QD.Lib.SlidingAverage
public import QD.Defs.M11.Cube
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The sliding transform has real entries; the `ℓ²` operator bound of `matOpNorm`

Shared by Proposition 16.3 and Proposition 17.1 (§16 ).

* `slidingTransform_im`, `transposeSum_im`: for the sliding average `𝒬` of a box and a real weight `υ`, the entries of
  `T = 1 + diag(υ - 1)𝒬` and the mass `ϖ = Tᵗ𝟙` are real.
* `sqrt_sum_mulVec_le`: `(∑ᵢ |(A φ)ᵢ|²)^{1/2} ≤ ‖A‖ (∑ᵢ |φᵢ|²)^{1/2}` for the `ℓ²` operator norm `matOpNorm`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.ResponseForms

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The entries of the sliding transform are real. -/
lemma slidingTransform_im (ℓ : ℕ) (υ : Λ → ℝ) (x y : Λ) : (slidingTransform (slidingAverage Λ ℓ) υ x y).im = 0 := by
  rw [slidingTransform, Matrix.add_apply, Matrix.diagonal_mul, QD.Lib.SlidingAverage.slidingAverage_apply,
    Complex.add_im, Matrix.one_apply]
  have h1 : ((if x = y then (1 : ℂ) else 0)).im = 0 := by split_ifs <;> simp
  rw [h1, zero_add, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- The mass `ϖ = Tᵗ𝟙` of the sliding transform is real. -/
lemma transposeSum_im (ℓ : ℕ) (υ : Λ → ℝ) (x : Λ) :
    (transposeSum (slidingTransform (slidingAverage Λ ℓ) υ) x).im = 0 := by
  rw [transposeSum, Matrix.mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.transpose_apply, mul_one, slidingTransform_im]

/-- The `ℓ²` norm of `A φ` is at most `‖A‖` times that of `φ`. -/
lemma sqrt_sum_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (φ : ι → ℂ) :
    √(∑ i, ‖(A *ᵥ φ) i‖ ^ 2) ≤ matOpNorm A * √(∑ i, ‖φ i‖ ^ 2) := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 φ)
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

end QD.Lib.ResponseForms
