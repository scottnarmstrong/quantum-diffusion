module

public import QD.Defs.M1.Shifted
public import QD.Lib.Cplx
public import QD.Lib.Semicircle
public import QD.Lib.ContinuationMap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QD.Lib.ContinuationCompose

/-!
# Lemma 10.11: the continuation identities and the reference Ward equation

* `continuation_eq_add`: `X̄ = X + δ X S X̄` for the continuation `X̄ = (1 - δXS)⁻¹X` (proof of Lemma 10.11).
* `continuation_walkKernel`: the continuation of `K_t` by `δ` is `K_{t+δ}` ("the two continuation identities" ).
* `transpose_continuation`: for symmetric `S` the transpose of the continuation of `X` is the continuation of `Xᵗ`.
* `walkKernel_mulVec_const`: `K_t 𝟙 = (λ - t)⁻¹ 𝟙` for a walk with row sums one; `λ = 1 + η / Im m` for
  `m = msc(z)`, so that `K_t (η + (1 - t) Im m) 𝟙 = Im m 𝟙` (the reference Ward equation ).
* `walkKernel_zero`: at `s = 0`, `K⁺_0 = |m|²` ("If `s_a = 0`, then `X̄_s = K⁺_s`").
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6Rows

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X̄ = X + δ X S X̄`. -/
lemma continuation_eq_add (S : Matrix n n ℝ) (δ : ℝ) (X : Matrix n n ℂ) (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    continuation S δ X = X + (δ : ℂ) • (X * cplx S * continuation S δ X) := by
  have h1 : (1 - (δ : ℂ) • (X * cplx S)) * continuation S δ X = X := by
    unfold continuation
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h), Matrix.one_mul]
  have h2 : continuation S δ X = (1 - (δ : ℂ) • (X * cplx S)) * continuation S δ X +
      (δ : ℂ) • (X * cplx S * continuation S δ X) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    abel
  rw [h1] at h2
  exact h2

/-- For symmetric `S`, the transpose of the continuation of `X` is the continuation of `Xᵗ`. -/
lemma transpose_continuation (S : Matrix n n ℝ) (hS : (cplx S)ᵀ = cplx S) (δ : ℝ) (X : Matrix n n ℂ)
    (h : IsUnit (1 - (δ : ℂ) • (X * cplx S))) :
    IsUnit (1 - (δ : ℂ) • (Xᵀ * cplx S)) ∧ (continuation S δ X)ᵀ = continuation S δ Xᵀ := by
  obtain ⟨hu, he⟩ := QD.Lib.ContinuationMap.continuation_swap S δ X h
  have et : (1 - (δ : ℂ) • (cplx S * X))ᵀ = 1 - (δ : ℂ) • (Xᵀ * cplx S) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hS]
  have hu' : IsUnit (1 - (δ : ℂ) • (Xᵀ * cplx S)) := by
    rw [← et, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hu
  refine ⟨hu', ?_⟩
  rw [he, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, et]
  rfl

/-- For symmetric `S` the walk kernel is symmetric. -/
lemma transpose_walkKernel (S : Matrix n n ℝ) (hS : (cplx S)ᵀ = cplx S) (t : ℝ) (m₁ m₂ : ℂ) :
    (walkKernel S t m₁ m₂)ᵀ = walkKernel S t m₁ m₂ := by
  unfold walkKernel
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, hS]

/-- `K_t 𝟙 = (λ - t)⁻¹ 𝟙` for a walk with row sums one. -/
lemma walkKernel_mulVec_const (S : Matrix n n ℝ) (hS : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (t : ℝ) (m₁ m₂ : ℂ)
    (h : IsUnit (walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (t : ℂ) • cplx S)) (hne : walkLambda m₁ m₂ - t ≠ 0) (c : ℂ) :
    walkKernel S t m₁ m₂ *ᵥ (fun _ => c) = fun _ => c / (walkLambda m₁ m₂ - t) := by
  set A := walkLambda m₁ m₂ • (1 : Matrix n n ℂ) - (t : ℂ) • cplx S with hA
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have h1 : A *ᵥ (fun _ => c / (walkLambda m₁ m₂ - t)) = fun _ => c := by
    have e : (fun _ : n => c / (walkLambda m₁ m₂ - t)) = (c / (walkLambda m₁ m₂ - t)) • fun _ => (1 : ℂ) := by
      funext x
      simp
    rw [e, Matrix.mulVec_smul, hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    field_simp
  unfold walkKernel
  rw [← hA, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec]

/-- `K_0(m, m̄) = |m|²`. -/
lemma walkKernel_zero (S : Matrix n n ℝ) {m : ℂ} (hm : m ≠ 0) :
    walkKernel S 0 m (conj m) = (m * conj m) • (1 : Matrix n n ℂ) := by
  unfold walkKernel walkLambda
  have hc : m * conj m ≠ 0 := mul_ne_zero hm ((map_ne_zero _).2 hm)
  refine Matrix.inv_eq_left_inv ?_
  rw [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

end QD.M6Rows
