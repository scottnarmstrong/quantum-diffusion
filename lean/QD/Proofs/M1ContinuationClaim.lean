module

public import QD.Statements.M1.M1ContinuationClaim
public import QD.Lib.Walk
public import QD.Lib.WardContinuation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Proof of the text claim `M1ContinuationClaim`

Algebra of the continuation `𝒴 = (1 - δXS)⁻¹X`, §5.4.
-/

public section

open scoped Matrix

namespace QD.M1ContinuationClaim

open QD.Lib.WardContinuation

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuation_kernel (S : Matrix n n ℝ) (s s' : ℝ) (m₁ m₂ : ℂ)
    (hA : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S))
    (hB : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s' : ℂ) • cplx S)) :
    IsUnit (1 - ((s' - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) ∧
      continuation S (s' - s) (walkKernel S s m₁ m₂) = walkKernel S s' m₁ m₂ := by
  unfold continuation walkKernel
  set A := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S with hAdef
  set B := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (s' : ℂ) • cplx S with hBdef
  have hAd := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have key : 1 - ((s' - s : ℝ) : ℂ) • (A⁻¹ * cplx S) = A⁻¹ * B := by
    have hBA : B = A - ((s' - s : ℝ) : ℂ) • cplx S := by
      rw [hAdef, hBdef, Complex.ofReal_sub, sub_smul]
      abel
    rw [hBA, mul_sub, Matrix.nonsing_inv_mul _ hAd, Matrix.mul_smul]
  rw [key]
  refine ⟨(Matrix.isUnit_nonsing_inv_iff.2 hA).mul hB, ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hAd, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hAd, mul_one]

private lemma compose (S : Matrix n n ℝ) (s s' s'' : ℝ) (X : Matrix n n ℂ)
    (h : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) :
    let Y := continuation S (s' - s) X
    (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) * (1 - ((s'' - s' : ℝ) : ℂ) • (Y * cplx S)) =
        1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S) ∧
      (IsUnit (1 - ((s'' - s' : ℝ) : ℂ) • (Y * cplx S)) ↔ IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S))) ∧
      (IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S)) →
        continuation S (s'' - s') Y = continuation S (s'' - s) X) := by
  intro Y
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have key : (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) * (1 - ((s'' - s' : ℝ) : ℂ) • (Y * cplx S)) =
      1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S) := by
    have hMY : (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) * Y = X :=
      Matrix.mul_nonsing_inv_cancel_left _ _ hd
    rw [mul_sub, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hMY, sub_sub, ← add_smul, ← Complex.ofReal_add,
      sub_add_sub_cancel']
  refine ⟨key, ?_, fun _ => ?_⟩
  · rw [← key]
    refine ⟨fun hN => h.mul hN, fun hMN => ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hMN
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hMN)
  · unfold continuation
    rw [← key, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rfl

/-- **Text claim `M1ContinuationClaim`**, §5.4. -/
theorem proof : QD.M1ContinuationClaim.Stmt := by
  intro cstar _ _ Λ _ c _ _ S
  have hS : (cplx S)ᵀ = cplx S := by
    ext x y
    exact congrArg Complex.ofReal (QD.Lib.Walk.walkMatrix_symm (cf := c) y x)
  exact ⟨QD.Lib.ContinuationMap.continuation_swap S, continuation_kernel S, wardPair_continuation S hS, compose S⟩

end QD.M1ContinuationClaim
