module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.Displacement
public import QD.Lib.Schur
public import QD.Lib.RootSites

/-!
# `M6EntriesClaim`: the sum over roots and Schur's test for `𝒱` (§10.3)
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6EntriesClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The triangle inequality in the direction index and Schur's test, for the Gram matrix `∑ B_i B_i^*`. -/
lemma norm_sum_gram_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℂ)
    (e : n → n → ℝ) (he : ∀ x y, 0 ≤ e x y) (h : ∀ x y, ∑ i, ‖B i x y‖ ^ 2 ≤ e x y ^ 2) (R : ℝ) (hR : 0 ≤ R)
    (hr : ∀ x, ∑ y, e x y ≤ R) (hc : ∀ y, ∑ x, e x y ≤ R) : ‖∑ i, B i * (B i)ᴴ‖ ≤ R ^ 2 := by
  have hent : ∀ x y, ‖(∑ i, B i * (B i)ᴴ) x y‖ ≤ ∑ w, e x w * e y w := by
    intro x y
    have h1 : (∑ i, B i * (B i)ᴴ) x y = ∑ w, ∑ i, B i x w * star (B i y w) := by
      rw [Matrix.sum_apply, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (he x w))
    · exact (Real.sqrt_le_left (he x w)).mpr (h x w)
    · exact (Real.sqrt_le_left (he y w)).mpr (h y w)
  have hrow : ∀ x, ∑ y, ∑ w, e x w * e y w ≤ R ^ 2 := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (he x w)).trans ?_
    rw [← Finset.sum_mul, sq]
    exact mul_le_mul_of_nonneg_right (hr x) hR
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (sq_nonneg R) (fun x => ?_) (fun y => ?_)
  · exact (Finset.sum_le_sum fun y _ => hent x y).trans (hrow x)
  · refine (Finset.sum_le_sum fun x _ => hent x y).trans ?_
    simp only [mul_comm (e _ _) (e y _)]
    exact hrow y

/-- The bound for `𝒱` from entrywise bounds in the direction index. -/
lemma familyVariance_le_of_entry {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℂ)
    (e : n → n → ℝ) (he : ∀ x y, 0 ≤ e x y) (h : ∀ x y, ∑ i, ‖B i x y‖ ^ 2 ≤ e x y ^ 2) (R : ℝ) (hR : 0 ≤ R)
    (hr : ∀ x, ∑ y, e x y ≤ R) (hc : ∀ y, ∑ x, e x y ≤ R) : familyVariance B ≤ R ^ 2 := by
  refine max_le (norm_sum_gram_le B e he h R hR hr hc) ?_
  have h2 := norm_sum_gram_le (fun i => (B i)ᴴ) (fun x y => e y x) (fun x y => he y x)
    (fun x y => by simpa only [Matrix.conjTranspose_apply, norm_star] using h y x) R hR hc hr
  simp only [Matrix.conjTranspose_conjTranspose] at h2
  exact h2

end QD.M6EntriesClaim
