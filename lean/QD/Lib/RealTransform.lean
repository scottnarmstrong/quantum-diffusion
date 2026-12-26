module

public import QD.Defs.M1.Transforms

/-!
# Library: the transform at `Δ = 0` does not depend on `τ`, and `‖A - B‖ = ‖B - A‖`
-/

public section

open scoped Matrix ENNReal

namespace QD.Lib

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The transform of a real conjugate pair does not depend on `τ > 0`. -/
theorem transformT_time (𝒬 : Matrix σ σ ℂ) {τ τ' : ℝ} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0) (vs : ℂ) (w : σ → ℂ) :
    transformT 𝒬 τ 0 vs w = transformT 𝒬 τ' 0 vs w := by
  have h : ∀ t : ℝ, t ≠ 0 → (t : ℂ) / (0 + t * vs) = vs⁻¹ := by
    intro t ht
    rw [zero_add, div_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht)]
  unfold transformT
  rw [h τ hτ, h τ' hτ']

theorem matOpNorm_sub_rev (A B : Matrix σ σ ℂ) : matOpNorm (A - B) = matOpNorm (B - A) := by
  unfold matOpNorm
  rw [map_sub, map_sub, norm_sub_rev]

end QD.Lib
