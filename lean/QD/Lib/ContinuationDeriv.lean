module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Library: the continuation `(1 - XΦ)⁻¹X` along curves
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace QD.Lib.ContinuationDeriv

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The derivatives of `(1 - XΦ)⁻¹` and of `(1 - XΦ)⁻¹X` along a curve. -/
lemma hasDerivAt_cont {X Φ : ℝ → Matrix Λ Λ ℂ} {X' Φ' : Matrix Λ Λ ℂ} {x : ℝ} (hX : HasDerivAt X X' x)
    (hΦ : HasDerivAt Φ Φ' x) (h : IsUnit (1 - X x * Φ x)) :
    HasDerivAt (fun y => (1 - X y * Φ y)⁻¹)
        ((1 - X x * Φ x)⁻¹ * (X' * Φ x + X x * Φ') * (1 - X x * Φ x)⁻¹) x ∧
      HasDerivAt (fun y => (1 - X y * Φ y)⁻¹ * X y)
        ((1 - X x * Φ x)⁻¹ * X' * (1 + Φ x * ((1 - X x * Φ x)⁻¹ * X x)) +
          (1 - X x * Φ x)⁻¹ * X x * Φ' * ((1 - X x * Φ x)⁻¹ * X x)) x := by
  obtain ⟨u, hu⟩ := h
  have hA : HasDerivAt (fun y => 1 - X y * Φ y) (-(X' * Φ x + X x * Φ')) x := (hX.mul hΦ).const_sub 1
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hf
  have h1 := hf.comp_hasDerivAt x hA
  have hinv : (↑u⁻¹ : Matrix Λ Λ ℂ) = (1 - X x * Φ x)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have e : (fun y => (1 - X y * Φ y)⁻¹) = Ring.inverse ∘ fun y => 1 - X y * Φ y := by
    funext y
    exact Matrix.nonsing_inv_eq_ringInverse _
  have hR : HasDerivAt (fun y => (1 - X y * Φ y)⁻¹)
      ((1 - X x * Φ x)⁻¹ * (X' * Φ x + X x * Φ') * (1 - X x * Φ x)⁻¹) x := by
    rw [e]
    refine h1.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg]
  refine ⟨hR, (hR.mul hX).congr_deriv ?_⟩
  set R := (1 - X x * Φ x)⁻¹
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

end QD.Lib.ContinuationDeriv
