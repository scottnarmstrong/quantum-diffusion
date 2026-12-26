module

public import QD.Defs.M1.Matrices
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The supplied trace sums for `g'_ι` give those for `S g'_ι` (§7.3)

The supplied bounds are the two trace sums of (7.10) for the coefficients `g'_ι`; the box estimate reads them for `S g'_ι`.
A symmetric stochastic `S` averages: `∑_k |(S v_k)_x|² ≤ ∑_y S_{xy} ∑_k |v_k(y)|²`, so the first sum at `x` is at most the largest
first sum, and the second sum does not increase (the column sums of `S` are one).
-/

public section

open scoped Matrix

namespace QD.M3BoxaltClaim

variable {σ κ : Type*} [Fintype σ]

/-- Averaging by a stochastic row. -/
lemma norm_cplx_mulVec_sq_le {S : Matrix σ σ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (v : σ → ℂ) (x : σ) : ‖(cplx S *ᵥ v) x‖ ^ 2 ≤ ∑ y, S x y * ‖v y‖ ^ 2 := by
  have h1 : ‖(cplx S *ᵥ v) x‖ ≤ ∑ y, S x y * ‖v y‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    simp [cplx, abs_of_nonneg (hS x y)]
  have h2 : (∑ y, S x y * ‖v y‖) ^ 2 ≤ (∑ y, S x y) * ∑ y, S x y * ‖v y‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hS x y)
      (fun y _ => mul_nonneg (hS x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
  rw [hrow x, one_mul] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The sum over a set of directions, averaged. -/
lemma sum_cplx_mulVec_sq_le {S : Matrix σ σ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (I : Finset κ) (v : κ → σ → ℂ) (x : σ) :
    ∑ k ∈ I, ‖(cplx S *ᵥ v k) x‖ ^ 2 ≤ ∑ y, S x y * ∑ k ∈ I, ‖v k y‖ ^ 2 := by
  refine (Finset.sum_le_sum fun k _ => norm_cplx_mulVec_sq_le hS hrow (v k) x).trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm

/-- The two trace sums for `S g'_ι` from those for `g'_ι`. -/
lemma trace_sums_cplx {ρ : Type*} {S : Matrix σ σ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (𝒮 : Finset ρ) (D : ρ → Finset κ) (v : κ → σ → ℂ) {T : ℝ}
    (h : ∀ x : σ, ∀ r ∈ 𝒮, √(∑ r' ∈ 𝒮, ∑ k ∈ D r', ‖v k x‖ ^ 2) + √(∑ x' : σ, ∑ k ∈ D r, ‖v k x'‖ ^ 2) ≤ T) :
    ∀ r ∈ 𝒮, ∀ x : σ,
      √(∑ r' ∈ 𝒮, ∑ k ∈ D r', ‖(cplx S *ᵥ v k) x‖ ^ 2) +
        √(∑ x' : σ, ∑ k ∈ D r, ‖(cplx S *ᵥ v k) x'‖ ^ 2) ≤ T := by
  intro r hr x
  set B : σ → ℝ := fun y => ∑ r' ∈ 𝒮, ∑ k ∈ D r', ‖v k y‖ ^ 2 with hB
  set a : ℝ := T - √(∑ x' : σ, ∑ k ∈ D r, ‖v k x'‖ ^ 2) with ha
  have hBa : ∀ y, B y ≤ a ^ 2 := by
    intro y
    have h1 : √(B y) ≤ a := by
      have := h y r hr
      rw [ha]
      linarith
    have h0 : 0 ≤ B y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc B y = √(B y) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have ha0 : 0 ≤ a := by
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨y⟩⟩
    · exact hσ.elim x
    · have := h y r hr
      rw [ha]
      linarith [Real.sqrt_nonneg (B y)]
  have hfirst : ∑ r' ∈ 𝒮, ∑ k ∈ D r', ‖(cplx S *ᵥ v k) x‖ ^ 2 ≤ a ^ 2 := by
    calc _ ≤ ∑ r' ∈ 𝒮, ∑ y, S x y * ∑ k ∈ D r', ‖v k y‖ ^ 2 :=
          Finset.sum_le_sum fun r' _ => sum_cplx_mulVec_sq_le hS hrow (D r') v x
      _ = ∑ y, S x y * B y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y, S x y * a ^ 2 := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hBa y) (hS x y)
      _ = a ^ 2 := by rw [← Finset.sum_mul, hrow x, one_mul]
  have hsecond : ∑ x' : σ, ∑ k ∈ D r, ‖(cplx S *ᵥ v k) x'‖ ^ 2 ≤ ∑ x' : σ, ∑ k ∈ D r, ‖v k x'‖ ^ 2 := by
    calc _ ≤ ∑ x' : σ, ∑ y, S x' y * ∑ k ∈ D r, ‖v k y‖ ^ 2 :=
          Finset.sum_le_sum fun x' _ => sum_cplx_mulVec_sq_le hS hrow (D r) v x'
      _ = ∑ y, (∑ x' : σ, S x' y) * ∑ k ∈ D r, ‖v k y‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun y _ => by
          rw [show ∑ x' : σ, S x' y = 1 from (Finset.sum_congr rfl fun x' _ => hsymm x' y).trans (hrow y), one_mul]
  have e1 : √(∑ r' ∈ 𝒮, ∑ k ∈ D r', ‖(cplx S *ᵥ v k) x‖ ^ 2) ≤ a := by
    refine (Real.sqrt_le_sqrt hfirst).trans_eq ?_
    exact Real.sqrt_sq ha0
  have e2 := Real.sqrt_le_sqrt hsecond
  rw [ha] at e1
  linarith

end QD.M3BoxaltClaim
