module

public import QD.Defs.M11.Cube
public import QD.Defs.M11.Response

/-!
# Proposition 16.3: the transform `T = Id + diag(υ - 𝟙)𝒬` and the mass `ϖ = Tᵗ𝟙` (§16.1)

The sliding average has real entries, so `T` has real entries and `ϖ` is real (`transposeSum_im`). The mass and the source are
`(Tᵗf)(x) = f(x) + ∑_y (υ_y - 1)𝒬_{yx} f(y)` (`transpose_mulVec_apply`; `ϖ = Tᵗ𝟙` is the case `f = 𝟙`),
so `(Tᵗf - ϖf)(x) = ∑_y (υ_y - 1)𝒬_{yx}(f(y) - f(x))` (`source_sub_mass`).
-/

@[expose] public section

open scoped Matrix

namespace QD.PHomresp

variable {Λ : Finset Site}

lemma slidingAverage_im (ℓ : ℕ) (x y : Λ) : (slidingAverage Λ ℓ x y).im = 0 := by
  unfold slidingAverage
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  · rfl

lemma slidingTransform_apply (𝒬 : Matrix Λ Λ ℂ) (υ : Λ → ℝ) (y x : Λ) :
    slidingTransform 𝒬 υ y x = (if y = x then 1 else 0) + ((υ y : ℂ) - 1) * 𝒬 y x := by
  simp [slidingTransform, Matrix.one_apply, Matrix.diagonal_mul]

lemma transpose_mulVec_apply (𝒬 : Matrix Λ Λ ℂ) (υ : Λ → ℝ) (f : Λ → ℂ) (x : Λ) :
    ((slidingTransform 𝒬 υ)ᵀ *ᵥ f) x = f x + ∑ y, ((υ y : ℂ) - 1) * 𝒬 y x * f y := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, slidingTransform_apply, add_mul,
    Finset.sum_add_distrib]
  simp

/-- **`ϖ` is real.** -/
lemma transposeSum_im (ℓ : ℕ) (υ : Λ → ℝ) (x : Λ) :
    (transposeSum (slidingTransform (slidingAverage Λ ℓ) υ) x).im = 0 := by
  rw [show transposeSum (slidingTransform (slidingAverage Λ ℓ) υ) x =
    ((slidingTransform (slidingAverage Λ ℓ) υ)ᵀ *ᵥ fun _ => 1) x from rfl, transpose_mulVec_apply, Complex.add_im,
    Complex.im_sum]
  simp [slidingAverage_im]

/-- `Tᵗf - ϖf`. -/
lemma source_sub_mass (𝒬 : Matrix Λ Λ ℂ) (υ : Λ → ℝ) (f : Λ → ℂ) (x : Λ) :
    ((slidingTransform 𝒬 υ)ᵀ *ᵥ f) x - transposeSum (slidingTransform 𝒬 υ) x * f x =
      ∑ y, ((υ y : ℂ) - 1) * 𝒬 y x * (f y - f x) := by
  rw [show transposeSum (slidingTransform 𝒬 υ) x = ((slidingTransform 𝒬 υ)ᵀ *ᵥ fun _ => 1) x from rfl,
    transpose_mulVec_apply, transpose_mulVec_apply, add_mul, one_mul, Finset.sum_mul]
  simp only [mul_one, mul_sub, Finset.sum_sub_distrib]
  ring

end QD.PHomresp
