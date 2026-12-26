module

public import QD.Lib.L1Shells
public import QD.Lib.DetBounds

/-!
# Library: Euclidean norms of combinations of rows, and bilinear forms bounded by the rows

The Euclidean norm `vecNorm2` of a linear combination of vectors is at most the sum of the norms weighted by the coefficients, and
the bilinear form `fᵗ (A + D) T f` (no conjugation) is bounded through the rows of `A`, the operator norm of `D` and `‖T‖ ≤ 1`
((5.15), §5.2; `WalkColumnsClaim`, `WalkWeightedClaim`).
-/

public section

open scoped Matrix

namespace QD.Lib.RowCombination

open QD.Lib.L1Shells

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- `‖∑_y u_y a_y‖₂ ≤ ∑_y |u_y| ‖a_y‖₂`. -/
lemma vecNorm2_combination_le (u : ι → ℂ) (a : ι → n → ℂ) :
    vecNorm2 (∑ y, u y • a y) ≤ ∑ y, ‖u y‖ * vecNorm2 (a y) := by
  simp only [vecNorm2_eq_norm, WithLp.toLp_sum, WithLp.toLp_smul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_smul _ _).le)

/-- `|fᵗ (A + D) T f| ≤ B ‖f‖₁ ‖f‖₂ + δ ‖f‖₂²` if the rows of `A` have norm at most `B`, `‖D‖ ≤ δ` and `‖T‖ ≤ 1`. -/
lemma norm_dot_mul_le_of_rows [DecidableEq n] (A D T : Matrix n n ℂ) {B δ : ℝ} (hA : ∀ x, vecNorm2 (A x) ≤ B)
    (hD : matOpNorm D ≤ δ) (hT : matOpNorm T ≤ 1) (f : n → ℂ) :
    ‖f ⬝ᵥ (((A + D) * T) *ᵥ f)‖ ≤ B * (∑ x, ‖f x‖) * vecNorm2 f + δ * vecNorm2 f ^ 2 := by
  have hdot : ∀ u v : n → ℂ, ‖u ⬝ᵥ v‖ ≤ vecNorm2 u * vecNorm2 v := by
    intro u v
    have h := QD.Lib.DetBounds.norm_dot_le_nv (star u) v
    rw [star_star] at h
    have hnv : ∀ w : n → ℂ, QD.Lib.nv w = vecNorm2 w := fun w => (vecNorm2_eq_norm w).symm
    have hu : vecNorm2 (star u) = vecNorm2 u := by simp [vecNorm2]
    rwa [hnv, hnv, hu] at h
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hD
  set g : n → ℂ := T *ᵥ f with hg
  have hgf : vecNorm2 g ≤ vecNorm2 f :=
    (vecNorm2_mulVec_le _ _).trans ((mul_le_mul_of_nonneg_right hT (vecNorm2_nonneg _)).trans_eq (one_mul _))
  have h1 : ‖f ⬝ᵥ (A *ᵥ g)‖ ≤ B * (∑ x, ‖f x‖) * vecNorm2 f := by
    have hrow : f ᵥ* A = ∑ x, f x • A x := by
      ext w
      simp [Matrix.vecMul, dotProduct]
    have h2 : vecNorm2 (f ᵥ* A) ≤ B * ∑ x, ‖f x‖ := by
      rw [hrow, Finset.mul_sum]
      refine (vecNorm2_combination_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)
    rw [Matrix.dotProduct_mulVec]
    exact (hdot _ _).trans (mul_le_mul h2 hgf (vecNorm2_nonneg _) ((vecNorm2_nonneg _).trans h2))
  have h3 : ‖f ⬝ᵥ (D *ᵥ g)‖ ≤ δ * vecNorm2 f ^ 2 := by
    have h4 : vecNorm2 (D *ᵥ g) ≤ δ * vecNorm2 f :=
      (vecNorm2_mulVec_le _ _).trans (mul_le_mul hD hgf (vecNorm2_nonneg _) hδ)
    refine (hdot _ _).trans ((mul_le_mul_of_nonneg_left h4 (vecNorm2_nonneg _)).trans_eq ?_)
    ring
  rw [← Matrix.mulVec_mulVec, ← hg, Matrix.add_mulVec, dotProduct_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h3)

end QD.Lib.RowCombination
