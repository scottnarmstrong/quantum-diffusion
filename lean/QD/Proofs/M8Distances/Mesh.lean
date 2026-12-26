module

public import QD.Defs.M1.Transforms
public import QD.Lib.MatrixBasics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 13.8: the polynomial mesh of horizons, the continuation in the horizon (proof of Lemma 13.8)

"Take the next point of a deterministic polynomial mesh for the horizon of each comparison. The continuation at fixed data has
derivative `𝒴S𝒴` in the horizon, where `𝒴` denotes the continued matrix."

* `continuation_sub_eq`: the resolvent identity in the horizon, `𝒴_{δ₂} - 𝒴_{δ₁} = (δ₂ - δ₁)𝒴_{δ₂}S𝒴_{δ₁}` where both inverses
  exist; so the difference quotient is `𝒴S𝒴` in the limit.
* `norm_continuation_sub_le`: `‖𝒴_{δ₂} - 𝒴_{δ₁}‖ ≤ |δ₂ - δ₁|‖𝒴_{δ₂}‖‖S‖‖𝒴_{δ₁}‖`; with polynomial bounds on `𝒴` a polynomial
  mesh step leaves a polynomially small change.
* `distSame_mesh_le`: the repeated-pair distance at two horizons, `(τ + η)‖Y - K‖`, changes by at most
  `|τ₂ - τ₁|‖Y₂ - K₂‖ + (τ₁ + η)(‖Y₂ - Y₁‖ + ‖K₂ - K₁‖)`; the walk kernels `K_{s'}` are themselves continuations
  (`M1ContinuationClaim`), so both changes come from `norm_continuation_sub_le`.
* `norm_centredC_sub_le_two`: the change of `C_τ = 𝒮ᵗ(1 - τXS)T` between two horizons and data,
  `‖S‖‖ΔT‖‖A'‖‖T'‖ + ‖𝒮‖‖τ'X' - τX‖‖S‖‖T'‖ + ‖𝒮‖‖A‖‖ΔT‖` (the same-horizon form is `norm_centredC_sub_le`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The resolvent identity in the horizon.** -/
lemma continuation_sub_eq (S : Matrix σ σ ℝ) (X : Matrix σ σ ℂ) {δ₁ δ₂ : ℝ}
    (h₁ : IsUnit (1 - (δ₁ : ℂ) • (X * cplx S))) (h₂ : IsUnit (1 - (δ₂ : ℂ) • (X * cplx S))) :
    continuation S δ₂ X - continuation S δ₁ X =
      ((δ₂ - δ₁ : ℝ) : ℂ) • (continuation S δ₂ X * cplx S * continuation S δ₁ X) := by
  set A₁ := 1 - (δ₁ : ℂ) • (X * cplx S)
  set A₂ := 1 - (δ₂ : ℂ) • (X * cplx S)
  have d₁ := (Matrix.isUnit_iff_isUnit_det A₁).1 h₁
  have d₂ := (Matrix.isUnit_iff_isUnit_det A₂).1 h₂
  have hA : A₁ - A₂ = ((δ₂ - δ₁ : ℝ) : ℂ) • (X * cplx S) := by
    simp only [A₁, A₂, Complex.ofReal_sub, sub_smul]; abel
  have e : A₂⁻¹ * X - A₁⁻¹ * X = A₂⁻¹ * (A₁ - A₂) * (A₁⁻¹ * X) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A₂⁻¹ A₁, ← Matrix.mul_assoc A₁, Matrix.mul_nonsing_inv _ d₁,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d₂, Matrix.one_mul]
  simp only [continuation]
  rw [e, hA, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc, A₁, A₂]

/-- **The change of the continuation between two horizons.** -/
lemma norm_continuation_sub_le (S : Matrix σ σ ℝ) (X : Matrix σ σ ℂ) {δ₁ δ₂ : ℝ}
    (h₁ : IsUnit (1 - (δ₁ : ℂ) • (X * cplx S))) (h₂ : IsUnit (1 - (δ₂ : ℂ) • (X * cplx S))) :
    ‖continuation S δ₂ X - continuation S δ₁ X‖ ≤
      |δ₂ - δ₁| * (‖continuation S δ₂ X‖ * ‖cplx S‖ * ‖continuation S δ₁ X‖) := by
  rw [continuation_sub_eq S X h₁ h₂, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- The trilinear expansion of the change of `C_τ` between two horizons. -/
lemma centredC_sub_eq_two (S : Matrix σ σ ℝ) (τ τ' : ℝ) (X X' T T' : Matrix σ σ ℂ) :
    centredC S τ' X' T' - centredC S τ X T =
      (cplx S * (T' - T))ᵀ * (1 - (τ' : ℂ) • (X' * cplx S)) * T' +
        (transformS S T)ᵀ * (-(((τ' : ℂ) • X' - (τ : ℂ) • X) * cplx S)) * T' +
        (transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * (T' - T) := by
  have e : transformS S T' = transformS S T + cplx S * (T' - T) := by
    simp only [transformS, Matrix.mul_sub]; abel
  simp only [centredC, e, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_one]
  abel

/-- **The change of `C_τ` between two horizons**, term by term. -/
lemma norm_centredC_sub_le_two (S : Matrix σ σ ℝ) (τ τ' : ℝ) (X X' T T' : Matrix σ σ ℂ) :
    ‖centredC S τ' X' T' - centredC S τ X T‖ ≤
      ‖cplx S‖ * ‖T' - T‖ * ‖1 - (τ' : ℂ) • (X' * cplx S)‖ * ‖T'‖ +
        ‖transformS S T‖ * (‖(τ' : ℂ) • X' - (τ : ℂ) • X‖ * ‖cplx S‖) * ‖T'‖ +
        ‖transformS S T‖ * ‖1 - (τ : ℂ) • (X * cplx S)‖ * ‖T' - T‖ := by
  rw [centredC_sub_eq_two]
  have tr := fun A : Matrix σ σ ℂ => QD.Lib.MatrixBasics.norm_transpose_le_self A
  have h1 : ‖(cplx S * (T' - T))ᵀ * (1 - (τ' : ℂ) • (X' * cplx S)) * T'‖ ≤
      ‖cplx S‖ * ‖T' - T‖ * ‖1 - (τ' : ℂ) • (X' * cplx S)‖ * ‖T'‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right ((tr _).trans (norm_mul_le _ _)) (norm_nonneg _)
  have h2 : ‖(transformS S T)ᵀ * (-(((τ' : ℂ) • X' - (τ : ℂ) • X) * cplx S)) * T'‖ ≤
      ‖transformS S T‖ * (‖(τ' : ℂ) • X' - (τ : ℂ) • X‖ * ‖cplx S‖) * ‖T'‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
    refine mul_le_mul (tr _) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [norm_neg]
    exact norm_mul_le _ _
  have h3 : ‖(transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * (T' - T)‖ ≤
      ‖transformS S T‖ * ‖1 - (τ : ℂ) • (X * cplx S)‖ * ‖T' - T‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (tr _) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

end QD.M8Distances
