module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul

/-!
# Proposition 22.3: comparing sums of quadratic forms entrywise

proof of Proposition 22.2: the block expansion of `⟨φ_t, 𝗆_q φ_t⟩` is compared term by term; a matrix with entries
bounded by `e` has `|u* N v| ≤ e n (‖u‖² + ‖v‖²)/2`, `n` the number of indices, and a double sum over `k, k' < L` of such forms
differs by at most `L² e n ∑_k ‖w_k‖²`.
-/

public section

open scoped Matrix

namespace QD.Wide

/-- A matrix with entries bounded by `e` has `|u* N v| ≤ e n (∑‖u‖² + ∑‖v‖²)/2`. -/
lemma norm_form_le_of_entries {ι : Type*} [Fintype ι] (N : Matrix ι ι ℂ) {e : ℝ} (he : 0 ≤ e)
    (hN : ∀ p q, ‖N p q‖ ≤ e) (u v : ι → ℂ) :
    ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * Fintype.card ι * ((∑ p, ‖u p‖ ^ 2) + ∑ q, ‖v q‖ ^ 2) / 2 := by
  have hexp : star u ⬝ᵥ (N *ᵥ v) = ∑ p, ∑ q, star (u p) * (N p q * v q) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have key : ∀ p q, ‖star (u p) * (N p q * v q)‖ ≤ e * (‖u p‖ * ‖v q‖) := fun p q => by
    rw [norm_mul, norm_mul, norm_star]
    have := hN p q
    have h0 := norm_nonneg (u p)
    have h0' := norm_nonneg (v q)
    calc ‖u p‖ * (‖N p q‖ * ‖v q‖) ≤ ‖u p‖ * (e * ‖v q‖) := by gcongr
      _ = e * (‖u p‖ * ‖v q‖) := by ring
  have h1 : ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * ((∑ p, ‖u p‖) * ∑ q, ‖v q‖) := by
    rw [hexp, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => key p q)
  have h2 : ∀ w : ι → ℂ, (∑ p, ‖w p‖) ^ 2 ≤ Fintype.card ι * ∑ p, ‖w p‖ ^ 2 := fun w => by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p => ‖w p‖)
  have h3 : (∑ p, ‖u p‖) * (∑ q, ‖v q‖) ≤ ((∑ p, ‖u p‖) ^ 2 + (∑ q, ‖v q‖) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((∑ p, ‖u p‖) - ∑ q, ‖v q‖)]
  calc ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * ((∑ p, ‖u p‖) * ∑ q, ‖v q‖) := h1
    _ ≤ e * (((∑ p, ‖u p‖) ^ 2 + (∑ q, ‖v q‖) ^ 2) / 2) := by gcongr
    _ ≤ e * ((Fintype.card ι * ∑ p, ‖u p‖ ^ 2 + Fintype.card ι * ∑ q, ‖v q‖ ^ 2) / 2) := by
        gcongr
        · exact h2 u
        · exact h2 v
    _ = _ := by ring

/-- **Entrywise comparison of a double sum of forms.** -/
lemma norm_sum_forms_sub_le {ι : Type*} [Fintype ι] (L : ℕ) (U V : ℕ → ℕ → Matrix ι ι ℂ) {e : ℝ} (he : 0 ≤ e)
    (hUV : ∀ k < L, ∀ k' < L, ∀ p q, ‖U k k' p q - V k k' p q‖ ≤ e) (w : ℕ → ι → ℂ) :
    ‖(∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L, star (w k) ⬝ᵥ (U k k' *ᵥ w k')) -
        ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L, star (w k) ⬝ᵥ (V k k' *ᵥ w k')‖ ≤
      L ^ 2 * (e * Fintype.card ι * ∑ k ∈ Finset.range L, ∑ p, ‖w k p‖ ^ 2) := by
  set S := ∑ k ∈ Finset.range L, ∑ p, ‖w k p‖ ^ 2
  have hS : ∀ k ∈ Finset.range L, ∑ p, ‖w k p‖ ^ 2 ≤ S := fun k hk =>
    Finset.single_le_sum (f := fun k => ∑ p, ‖w k p‖ ^ 2) (fun _ _ => by positivity) hk
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ k ∈ Finset.range L, ‖(∑ k' ∈ Finset.range L, star (w k) ⬝ᵥ (U k k' *ᵥ w k')) -
      ∑ k' ∈ Finset.range L, star (w k) ⬝ᵥ (V k k' *ᵥ w k')‖ ≤ L * (e * Fintype.card ι * S) := by
    intro k hk
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ k' ∈ Finset.range L, ‖star (w k) ⬝ᵥ (U k k' *ᵥ w k') - star (w k) ⬝ᵥ (V k k' *ᵥ w k')‖ ≤
        e * Fintype.card ι * S := by
      intro k' hk'
      rw [← dotProduct_sub, ← Matrix.sub_mulVec]
      refine (norm_form_le_of_entries _ he (fun p q => ?_) _ _).trans ?_
      · rw [Matrix.sub_apply]
        exact hUV k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') p q
      · have := hS k hk
        have := hS k' hk'
        have h0 : 0 ≤ e * Fintype.card ι := by positivity
        calc e * Fintype.card ι * ((∑ p, ‖w k p‖ ^ 2) + ∑ q, ‖w k' q‖ ^ 2) / 2
            ≤ e * Fintype.card ι * (S + S) / 2 := by gcongr
          _ = e * Fintype.card ι * S := by ring
    refine (Finset.sum_le_sum h2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end QD.Wide
