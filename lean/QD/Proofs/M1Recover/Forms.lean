module

public import QD.Defs.M1.Matrices
public import QD.Lib.RelNormForms
import QD.Lib.DirichletForms
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Bounds for sesquilinear forms of matrices

The operator norm of a matrix whose form is bounded against a form below the identity. The Cauchy–Schwarz inequality for a positive
semidefinite form and the bound for a Hermitian form squeezed between `±kΦ` are in `QD.Lib.DirichletForms`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib.RelNormForms QD.Lib.DirichletForms

namespace QD.M1Recover

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_le_of_norm_form_le {Φ Y : Matrix n n ℂ} {k : ℝ} (hk : 0 ≤ k) (hΦ : (1 - Φ).PosSemidef)
    (h : ∀ f w : n → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ k * formLen Φ f * formLen Φ w) : ‖Y‖ ≤ k := by
  have hself : ∀ u : n → ℂ, (star u ⬝ᵥ u).re = ‖WithLp.toLp 2 u‖ ^ 2 := by
    intro u
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  have hlen : ∀ u : n → ℂ, formLen Φ u ≤ ‖WithLp.toLp 2 u‖ := by
    intro u
    have h0 := formRe_nonneg hΦ u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg, hself] at h0
    exact (Real.sqrt_le_sqrt h0).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
  set u := Matrix.toEuclideanCLM (𝕜 := ℂ) Y v with hu
  have hu' : u.ofLp = Y *ᵥ v.ofLp := Matrix.ofLp_toEuclideanCLM _ _
  have h1 := h u.ofLp v.ofLp
  rw [← hu'] at h1
  have h2 : ‖u‖ ^ 2 ≤ k * ‖u‖ * ‖v‖ := by
    have h3 : ‖u‖ ^ 2 ≤ ‖star u.ofLp ⬝ᵥ u.ofLp‖ := by
      rw [← WithLp.toLp_ofLp 2 u, ← hself]
      exact Complex.re_le_norm _
    refine h3.trans (h1.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hlen _) hk) (hlen _) (formLen_nonneg _ _)
      (mul_nonneg hk (norm_nonneg _))
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_left (by linear_combination h2) h0

end QD.M1Recover
