module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 10.10, Step 1: the level along a curve

Along a curve `t ↦ X_t` of invertible matrices on which `Tr X_t⁻²` is constant (the equation (10.9) of the level, with
`X_t = λ_t - 𝒦_t`), the first variation is `Tr(X⁻³ X') = 0` and the second variation is
`Tr(X⁻³ X'') = 2 Tr(X⁻³ X' X⁻¹ X') + Tr(X⁻² X' X⁻² X')` ("expanding the two inverse factors to second order").
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace, as a continuous real linear map. -/
noncomputable def traceCLM : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℝ ℂ)

lemma hasDerivAt_trace {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {y : ℝ} (h : HasDerivAt X X' y) :
    HasDerivAt (fun t => (X t).trace) X'.trace y := by
  have hL : HasFDerivAt (traceCLM (n := n)) traceCLM (X y) := traceCLM.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt y hL h

/-- The inverse along a curve of invertible matrices. -/
lemma hasDerivAt_inv_curve {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {y : ℝ} (h : HasDerivAt X X' y)
    (hu : IsUnit (X y)) : HasDerivAt (fun t => (X t)⁻¹) (-((X y)⁻¹ * X' * (X y)⁻¹)) y := by
  obtain ⟨u, hu⟩ := hu
  have hinv : (X y)⁻¹ = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have hR : HasFDerivAt (Ring.inverse : Matrix n n ℂ → Matrix n n ℂ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) (X y) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have hcomp := HasFDerivAt.comp_hasDerivAt y hR h
  have hfun : (fun t => (X t)⁻¹) = Ring.inverse ∘ X := by
    funext t
    exact Matrix.nonsing_inv_eq_ringInverse (X t)
  rw [hfun, hinv]
  convert hcomp using 1
  simp

/-- The square of the inverse along the curve. -/
lemma hasDerivAt_inv_sq {X : ℝ → Matrix n n ℂ} {X' : Matrix n n ℂ} {y : ℝ} (h : HasDerivAt X X' y)
    (hu : IsUnit (X y)) :
    HasDerivAt (fun t => ((X t)⁻¹ * (X t)⁻¹).trace) (-(2 * ((X y)⁻¹ * (X y)⁻¹ * (X y)⁻¹ * X').trace)) y := by
  have hR := hasDerivAt_inv_curve h hu
  have h2 := hasDerivAt_trace (hR.mul hR)
  convert h2 using 1
  set R := (X y)⁻¹
  have e1 : (R * X' * R * R).trace = (R * R * R * X').trace := by
    rw [show R * X' * R * R = (R * X') * (R * R) by noncomm_ring, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  have e2 : (R * (R * X' * R)).trace = (R * R * R * X').trace := by
    rw [show R * (R * X' * R) = (R * R * X') * R by noncomm_ring, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [neg_mul, mul_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_neg, e1, e2]
  ring

/-- **First variation.** If `Tr X_t⁻²` is constant, then `Tr(X⁻³ X') = 0`. -/
lemma trace_cube_mul_eq_zero {X X₁ : ℝ → Matrix n n ℂ} {κ : ℂ} (hX : ∀ y, HasDerivAt X (X₁ y) y)
    (hu : ∀ y, IsUnit (X y)) (hc : ∀ y, ((X y)⁻¹ * (X y)⁻¹).trace = κ) (y : ℝ) :
    ((X y)⁻¹ * (X y)⁻¹ * (X y)⁻¹ * X₁ y).trace = 0 := by
  have h1 := hasDerivAt_inv_sq (hX y) (hu y)
  have hfun : (fun t => ((X t)⁻¹ * (X t)⁻¹).trace) = fun _ => κ := funext hc
  rw [hfun] at h1
  have h0 := h1.unique (hasDerivAt_const y κ)
  have h2 : (2 : ℂ) * ((X y)⁻¹ * (X y)⁻¹ * (X y)⁻¹ * X₁ y).trace = 0 := neg_eq_zero.1 h0
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Second variation.** If `Tr X_t⁻²` is constant and `X'` is differentiable at `0` with derivative `X''`, then
`Tr(R³ X'') = 2 Tr(R³ X' R X') + Tr(R² X' R² X')` with `R = X_0⁻¹`. -/
lemma trace_second_variation {X X₁ : ℝ → Matrix n n ℂ} {X₂ : Matrix n n ℂ} {κ : ℂ}
    (hX : ∀ y, HasDerivAt X (X₁ y) y) (hX₁ : HasDerivAt X₁ X₂ 0) (hu : ∀ y, IsUnit (X y))
    (hc : ∀ y, ((X y)⁻¹ * (X y)⁻¹).trace = κ) :
    ((X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * X₂).trace =
      2 * ((X 0)⁻¹ * (X 0)⁻¹ * (X 0)⁻¹ * X₁ 0 * (X 0)⁻¹ * X₁ 0).trace +
        ((X 0)⁻¹ * (X 0)⁻¹ * X₁ 0 * (X 0)⁻¹ * (X 0)⁻¹ * X₁ 0).trace := by
  have hR := hasDerivAt_inv_curve (hX 0) (hu 0)
  have hD := hasDerivAt_trace (((hR.mul hR).mul hR).mul hX₁)
  have hfun : (fun t => ((X t)⁻¹ * (X t)⁻¹ * (X t)⁻¹ * X₁ t).trace) = fun _ => (0 : ℂ) :=
    funext (trace_cube_mul_eq_zero hX hu hc)
  have hD' : HasDerivAt (fun t => ((X t)⁻¹ * (X t)⁻¹ * (X t)⁻¹ * X₁ t).trace) _ 0 := hD
  rw [hfun] at hD'
  have h0 := hD'.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  simp only [Pi.mul_apply] at h0
  set R := (X 0)⁻¹
  set A := X₁ 0
  have e1 : (R * A * R * R * R * A).trace = (R * R * R * A * R * A).trace := by
    rw [show R * A * R * R * R * A = (R * A) * (R * R * R * A) by noncomm_ring, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  have hexp : ((-(R * A * R) * R + R * -(R * A * R)) * R + R * R * -(R * A * R)) * A + R * R * R * X₂ =
      R * R * R * X₂ - (R * A * R * R * R * A + R * R * A * R * R * A + R * R * R * A * R * A) := by
    noncomm_ring
  rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, e1] at h0
  linear_combination h0

end QD.M6Pole
