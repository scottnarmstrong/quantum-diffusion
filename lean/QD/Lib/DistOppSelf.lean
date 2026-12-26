module

public import QD.Lib.Transforms

/-!
# Library: `distOpp` vanishes on the diagonal
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `distOpp` vanishes on the diagonal. -/
lemma distOpp_self (S : Matrix n n ℝ) (𝒬 : Matrix n n ℂ) (τ : ℝ) (Δ vs : ℂ) (v : n → ℂ) (X : Matrix n n ℂ) :
    distOpp S 𝒬 τ Δ vs v X v X = 0 := by
  have hm : ∀ A : Matrix n n ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  simp [distOpp, hm, QD.Lib.Transforms.relNorm_zero]

end QD.Lib
