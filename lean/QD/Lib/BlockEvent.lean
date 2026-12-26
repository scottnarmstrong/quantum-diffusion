module

public import QD.Defs.M1.Matrices
public import QD.Lib.BranchRegularity.Branch
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Library: matrices with bounded site blocks

The norm of a (rectangular) matrix on fixed finite sets of sites from the norms of its `M × M` site blocks, and the
measurability of the event that some block of a matrix is large.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.Lib.BlockEvent

variable {S T : Type*} [Fintype S] [Fintype T] {M : ℕ}

/-- A matrix whose site blocks have norm at most `β` maps with norm at most `|S| |T| β`. -/
lemma sum_norm_sq_le_of_blocks (W : Matrix (S × Fin M) (T × Fin M) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x y, matOpNorm (Matrix.of fun o o' => W (x, o) (y, o')) ≤ β) (u : T × Fin M → ℂ) :
    ∑ p, ‖(W *ᵥ u) p‖ ^ 2 ≤ ((Fintype.card S : ℝ) * Fintype.card T * β) ^ 2 * ∑ p, ‖u p‖ ^ 2 := by
  set N : ℝ := √(∑ p, ‖u p‖ ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ p, ‖u p‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set v : T → EuclideanSpace ℂ (Fin M) := fun y => WithLp.toLp 2 fun o => u (y, o) with hv
  have hvN : ∀ y, ‖v y‖ ≤ N := fun y => by
    rw [EuclideanSpace.norm_eq, hN]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun y => ∑ o, ‖u (y, o)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  have hx : ∀ x, ∑ o, ‖(W *ᵥ u) (x, o)‖ ^ 2 ≤ (Fintype.card T * (β * N)) ^ 2 := by
    intro x
    set w : EuclideanSpace ℂ (Fin M) := ∑ y, Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun o o' => W (x, o) (y, o')) (v y) with hw
    have e : ∑ o, ‖(W *ᵥ u) (x, o)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun o _ => ?_
      congr 2
      have h1 : w o = ∑ y, ∑ o', W (x, o) (y, o') * u (y, o') := by
        rw [hw, WithLp.ofLp_sum, Finset.sum_apply]
        rfl
      rw [h1]
      exact Fintype.sum_prod_type (fun p => W (x, o) p * u p)
    rw [e]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => β * N) fun y _ => ?_).trans_eq ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (h x y) (hvN y) (norm_nonneg _) hβ
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN2]
  have h1 : (Fintype.card S : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq ?_
  ring

/-- The event that some block of a matrix is large is measurable. -/
lemma measurableSet_blocks {σ : Type*} [Fintype σ] (β : ℝ) :
    MeasurableSet {A : Matrix (σ × Fin M) (σ × Fin M) ℂ | ¬ ∀ x y : σ, matOpNorm (block A x y) ≤ β} := by
  refine MeasurableSet.compl (s := {A : Matrix (σ × Fin M) (σ × Fin M) ℂ |
    ∀ x y : σ, matOpNorm (block A x y) ≤ β}) ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => ?_
  have h1 : Continuous fun A : Matrix (σ × Fin M) (σ × Fin M) ℂ => block A x y :=
    continuous_matrix fun i j => (continuous_apply (y, j)).comp (continuous_apply (x, i))
  exact (isClosed_le (QD.Lib.BranchRegularity.continuous_matOpNorm.comp h1) continuous_const).measurableSet

end QD.Lib.BlockEvent
