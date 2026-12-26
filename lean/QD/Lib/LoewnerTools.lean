module

public import QD.Defs.Observables.Laws
public import QD.Defs.Model.Semicircle
public import QD.Lib.QuadOpNorm

/-!
# Loewner bounds of real `3 × 3` matrices

`IsLoewnerBetween lo hi S` is monotone in the bounds, stable under perturbation in operator norm (widen by `d`), and gives
positive semidefiniteness for a symmetric `S` when `lo ≥ 0`.
-/

@[expose] public section

namespace QD.Lib.LoewnerTools

lemma dot_self_nonneg (ξ : Fin 3 → ℝ) : 0 ≤ dotProduct ξ ξ :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)

lemma loewner_mono {lo hi lo' hi' : ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ} (h : IsLoewnerBetween lo hi S) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') : IsLoewnerBetween lo' hi' S := by
  intro ξ
  have hξ := dot_self_nonneg ξ
  obtain ⟨h1, h2⟩ := h ξ
  exact ⟨(mul_le_mul_of_nonneg_right hlo hξ).trans h1, h2.trans (mul_le_mul_of_nonneg_right hhi hξ)⟩

lemma matOpNorm_sub_comm (X Y : Matrix (Fin 3) (Fin 3) ℝ) : matOpNorm (X - Y) = matOpNorm (Y - X) := by
  unfold matOpNorm
  rw [map_sub, map_sub, norm_sub_rev]

/-- A nearby matrix is between the widened bounds. -/
lemma loewner_of_near {lo hi d : ℝ} {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ} (h : IsLoewnerBetween lo hi S₁)
    (hd : matOpNorm (S₂ - S₁) ≤ d) : IsLoewnerBetween (lo - d) (hi + d) S₂ := by
  intro ξ
  have hq := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (S₂ - S₁) ξ
  rw [Matrix.sub_mulVec, dotProduct_sub] at hq
  have hm : matOpNorm (S₂ - S₁) * dotProduct ξ ξ ≤ d * dotProduct ξ ξ :=
    mul_le_mul_of_nonneg_right hd (dot_self_nonneg ξ)
  obtain ⟨h1, h2⟩ := h ξ
  constructor <;> nlinarith only [abs_le.1 hq, hm, h1, h2]

/-- A symmetric matrix with a nonnegative lower bound is positive semidefinite. -/
lemma posSemidef_of_loewner {lo hi : ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (h : IsLoewnerBetween lo hi S)
    (hlo : 0 ≤ lo) : S.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS
  · rw [star_trivial]
    exact (mul_nonneg hlo (dot_self_nonneg x)).trans (h x).1

end QD.Lib.LoewnerTools
