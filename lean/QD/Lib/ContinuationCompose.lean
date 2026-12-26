module

public import QD.Defs.M1.Shifted
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Continuations compose, and the continuation of the walk kernel
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.ContinuationCompose

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The continuation of the walk kernel. -/
lemma continuation_walkKernel (S : Matrix n n ℝ) (t δ : ℝ) (m₁ m₂ : ℂ)
    (h₁ : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (t : ℂ) • cplx S))
    (h₂ : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - ((t + δ : ℝ) : ℂ) • cplx S)) :
    IsUnit (1 - (δ : ℂ) • (walkKernel S t m₁ m₂ * cplx S)) ∧
      continuation S δ (walkKernel S t m₁ m₂) = walkKernel S (t + δ) m₁ m₂ := by
  set A := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (t : ℂ) • cplx S with hA
  set A' := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - ((t + δ : ℝ) : ℂ) • cplx S with hA'
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h₁
  have hd' := (Matrix.isUnit_iff_isUnit_det _).1 h₂
  have e : 1 - (δ : ℂ) • (walkKernel S t m₁ m₂ * cplx S) = A⁻¹ * A' := by
    have e1 : A' = A - (δ : ℂ) • cplx S := by
      rw [hA', hA]
      push_cast
      rw [add_smul]
      abel
    rw [e1, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hd, Matrix.mul_smul]
    rfl
  refine ⟨e ▸ ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det A hd).mul hd')
  · unfold continuation
    rw [e, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd, Matrix.mul_assoc]
    change A'⁻¹ * (A * A⁻¹) = A'⁻¹
    rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

variable {S : Matrix n n ℝ}

/-- Continuations compose: `𝒴` from `X` by `δ + b` is the continuation by `δ` of the continuation by `b`. -/
lemma continuation_add {δ b : ℝ} {X : Matrix n n ℂ} (h : IsUnit (1 - (b : ℂ) • (X * cplx S))) :
    continuation S (δ + b) X = continuation S δ (continuation S b X) := by
  set A := 1 - (b : ℂ) • (X * cplx S) with hA
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 h
  have e : 1 - (δ : ℂ) • (continuation S b X * cplx S) = A⁻¹ * (1 - ((δ + b : ℝ) : ℂ) • (X * cplx S)) := by
    have e1 : 1 - ((δ + b : ℝ) : ℂ) • (X * cplx S) = A - (δ : ℂ) • (X * cplx S) := by
      rw [hA, Complex.ofReal_add, add_smul]
      abel
    rw [e1, mul_sub, Matrix.nonsing_inv_mul _ hd, continuation, mul_smul_comm, mul_assoc]
  have hc : continuation S b X = A⁻¹ * X := rfl
  change (1 - ((δ + b : ℝ) : ℂ) • (X * cplx S))⁻¹ * X =
    (1 - (δ : ℂ) • (continuation S b X * cplx S))⁻¹ * continuation S b X
  rw [e, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd, hc, mul_assoc, ← mul_assoc A,
    Matrix.mul_nonsing_inv _ hd, one_mul]

end QD.Lib.ContinuationCompose
