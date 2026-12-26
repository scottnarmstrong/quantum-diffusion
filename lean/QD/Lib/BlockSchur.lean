module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: Schur's test for blocks

The `ℓ²` operator norm of an orbital matrix is at most `S` when the norms of its blocks are bounded by a symmetric kernel with row
sums at most `S` (§6, and the proof of Lemma 11.2).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BlockSchur

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Block Schur test. -/
lemma norm_le_of_block_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (K : Λ → Λ → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hK : ∀ x y, 0 ≤ K x y) (hsymm : ∀ x y, K x y = K y x) (hrow : ∀ x, ∑ y, K x y ≤ S)
    (hb : ∀ x y, ‖block A x y‖ ≤ K x y) : ‖A‖ ≤ S := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun v => ?_
  let f : Λ → EuclideanSpace ℂ (Fin M) := fun y => WithLp.toLp 2 fun b => v.ofLp (y, b)
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) A v with hw
  let g : Λ → EuclideanSpace ℂ (Fin M) := fun x => WithLp.toLp 2 fun a => w.ofLp (x, a)
  have hsplit : ∀ u : EuclideanSpace ℂ (Λ × Fin M),
      ‖u‖ ^ 2 = ∑ x : Λ, ‖(WithLp.toLp 2 fun a => u.ofLp (x, a) : EuclideanSpace ℂ (Fin M))‖ ^ 2 := fun u => by
    simp only [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_prod_type _
  have hg : ∀ x, g x = ∑ y, Matrix.toEuclideanCLM (𝕜 := ℂ) (block A x y) (f y) := fun x => by
    refine PiLp.ext fun a => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [g, f, hw, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, block]
    exact Fintype.sum_prod_type _
  have key : ∀ x, ‖g x‖ ^ 2 ≤ S * ∑ y, K x y * ‖f y‖ ^ 2 := by
    intro x
    have h1 : ‖g x‖ ≤ ∑ y, K x y * ‖f y‖ := by
      rw [hg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)
    have h2 : (∑ y, K x y * ‖f y‖) ^ 2 ≤ (∑ y, K x y) * ∑ y, K x y * ‖f y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hK x y)
        (fun y _ => mul_nonneg (hK x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (hrow x) (Finset.sum_nonneg fun y _ => mul_nonneg (hK x y) (sq_nonneg _))
  refine le_of_sq_le_sq ?_ (mul_nonneg hS (norm_nonneg _))
  rw [hsplit w, mul_pow, hsplit v]
  refine (Finset.sum_le_sum fun x _ => key x).trans ?_
  rw [← Finset.mul_sum, sq S, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hS
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp_rw [hsymm _ y]
  exact hrow y

end QD.Lib.BlockSchur
