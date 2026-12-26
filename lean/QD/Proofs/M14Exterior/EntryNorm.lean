module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lemma 19.6, Step 4: the operator norm is at most the sum of the entries

proof of Lemma 19.6. We test the norm on the coordinate pairs: `‖A‖ ≤ ∑_{ij} |A_{ij}|`, so a large norm of a
compression with `n` coordinates gives an entry larger than `‖A‖/n²`. This replaces the paper's nets and rotations.
-/

@[expose] public section

open scoped Matrix

namespace QD.M14Exterior

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖A‖ ≤ ∑_{ij} |A_{ij}|`. -/
lemma matOpNorm_le_entrySum (A : Matrix n n ℂ) : matOpNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  set S := ∑ i, ∑ j, ‖A i j‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS0 fun v => ?_
  set z := Matrix.toEuclideanCLM (𝕜 := ℂ) A v with hz
  have hzi : ∀ i, ‖z i‖ ≤ ∑ j, ‖A i j‖ * ‖v‖ := by
    intro i
    have e : z i = (A *ᵥ v.ofLp) i := by
      rw [hz]
      rfl
    rw [e, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
  have h1 : ‖z‖ ^ 2 ≤ S * (‖v‖ * ‖z‖) := by
    rw [EuclideanSpace.norm_sq_eq, hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq, Finset.sum_mul]
    calc ‖z i‖ * ‖z i‖ ≤ (∑ j, ‖A i j‖ * ‖v‖) * ‖z‖ :=
          mul_le_mul (hzi i) (PiLp.norm_apply_le z i) (norm_nonneg _)
            (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ∑ j, ‖A i j‖ * (‖v‖ * ‖z‖) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  rcases (norm_nonneg z).lt_or_eq with h0 | h0
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith
  · rw [← h0]
    exact mul_nonneg hS0 (norm_nonneg v)

/-- A matrix all of whose entries are at most `L` has norm at most `n² L`. -/
lemma matOpNorm_le_of_entries (A : Matrix n n ℂ) {L : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ L) :
    matOpNorm A ≤ (Fintype.card n : ℝ) ^ 2 * L := by
  refine (matOpNorm_le_entrySum A).trans ?_
  have h : ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : n, ∑ _j : n, L :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hA i j
  simpa [Finset.sum_const, Finset.card_univ, sq, mul_assoc] using h

end QD.M14Exterior
