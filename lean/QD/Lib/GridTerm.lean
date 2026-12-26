module

public import QD.Defs.M1.Walk
public import QD.Lib.PairBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the grid term of the transform is bounded by the cell root mean square

proof of Proposition 11.1 with §3.1. For the averaging matrix `𝒬` of a grid,
`(diag(w) 𝒬)^* diag(w) 𝒬 = diag(e) 𝒬` with `e` the cell means of `|w|²`, so `‖diag(w) 𝒬‖` is at most the largest cell root
mean square of `w`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.GridTerm

variable {Λ : Finset (Fin 3 → ℤ)}

lemma part_eq_iff_mem_part (𝒢 : Finpartition Λ) (x z : Λ) : 𝒢.part z.1 = 𝒢.part x.1 ↔ z.1 ∈ 𝒢.part x.1 :=
  (𝒢.mem_part_iff_part_eq_part z.2 x.2).symm

lemma cellAverage_of_eq {𝒢 : Finpartition Λ} {x z : Λ} (h : 𝒢.part z.1 = 𝒢.part x.1) (y : Λ) :
    cellAverage 𝒢 z y = cellAverage 𝒢 x y := by
  unfold cellAverage
  rw [h]

/-- One term of `(diag(w) 𝒬)^* diag(w) 𝒬`. -/
lemma term_eq (𝒢 : Finpartition Λ) (w : Λ → ℂ) (x y z : Λ) :
    star ((Matrix.diagonal w * cellAverage 𝒢) z x) * (Matrix.diagonal w * cellAverage 𝒢) z y =
      if 𝒢.part z.1 = 𝒢.part x.1 then ((‖w z‖ ^ 2 : ℝ) : ℂ) * (((𝒢.part x.1).card : ℂ)⁻¹ * cellAverage 𝒢 x y)
      else 0 := by
  simp only [Matrix.diagonal_mul]
  split_ifs with h
  · rw [cellAverage_of_eq h y]
    have e : cellAverage 𝒢 z x = ((𝒢.part x.1).card : ℂ)⁻¹ := by
      unfold cellAverage
      rw [ite_eq_left h, h]
    rw [e, star_mul', star_inv₀, star_natCast, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
    ring
  · have e : cellAverage 𝒢 z x = 0 := by
      unfold cellAverage
      rw [ite_eq_right h]
    rw [e, mul_zero, star_zero, zero_mul]

/-- `(diag(w) 𝒬)^* diag(w) 𝒬 = diag(e) 𝒬`. -/
lemma conjTranspose_mul_self_eq (𝒢 : Finpartition Λ) (w : Λ → ℂ) :
    (Matrix.diagonal w * cellAverage 𝒢)ᴴ * (Matrix.diagonal w * cellAverage 𝒢) =
      Matrix.diagonal (fun x => ((boxMean (𝒢.part x.1) fun z => ‖w z‖ ^ 2 : ℝ) : ℂ)) * cellAverage 𝒢 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.conjTranspose_apply]
  rw [Finset.sum_congr rfl fun z _ => term_eq 𝒢 w x y z, ← Finset.sum_filter, ← Finset.sum_mul, boxMean,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, div_eq_mul_inv, mul_assoc]
  congr 2
  exact Finset.filter_congr fun z _ => part_eq_iff_mem_part 𝒢 x z

/-- **The grid term is bounded by the cell root mean square.** -/
theorem norm_diagonal_mul_cellAverage_le (𝒢 : Finpartition Λ) (w : Λ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ Q ∈ 𝒢.parts, boxMean Q (fun z => ‖w z‖ ^ 2) ≤ r ^ 2) :
    ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ r := by
  have hd : ‖(Matrix.diagonal (fun x => ((boxMean (𝒢.part x.1) fun z => ‖w z‖ ^ 2 : ℝ) : ℂ)) : Matrix Λ Λ ℂ)‖ ≤
      r ^ 2 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (sq_nonneg r)).2 fun x => ?_
    have hx := h _ (𝒢.part_mem.2 x.2)
    have h0 : 0 ≤ boxMean (𝒢.part x.1) fun z => ‖w z‖ ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun z _ => sq_nonneg _) (Nat.cast_nonneg _)
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact hx
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.diagonal w * cellAverage 𝒢)
  rw [conjTranspose_mul_self_eq] at h2
  have h3 := (norm_mul_le _ _).trans (mul_le_mul hd (QD.Lib.PairBounds.norm_cellAverage_le 𝒢) (norm_nonneg _)
    (sq_nonneg r))
  rw [h2, mul_one] at h3
  have hn := norm_nonneg (Matrix.diagonal w * cellAverage 𝒢)
  exact (mul_self_le_mul_self_iff hn hr).2 (by rw [← sq r]; exact h3)

end QD.Lib.GridTerm
