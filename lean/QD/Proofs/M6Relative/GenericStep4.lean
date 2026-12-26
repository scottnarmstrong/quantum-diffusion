module

public import QD.Proofs.M6Relative.GenericTail
public import QD.Lib.BoxEntries

/-!
# Lemma 10.7, Step 4 (generic, for `C°` and `𝒞`): the relative norm of the sum of the box increments (proof of Lemma 10.7)

"For the middle parts, the numbers of pairs per box … For the outer parts we can sum over all sites and groups … By subtraction
in (10.31), the first parts therefore have norm at most `C_qM^{-0.52}` per box. Their boxes have bounded overlap. Applying
(6.29) with `n₁ ≤ Ch₀M^{0.002}` gives the desired bound `C_qM^{-0.516}`."

`relNorm_boxes_of_cuts` is `relNorm_sum_boxes_le` (Corollary 6.11 with `ℰ = ℰ_{τ,η}`, `r = h₀`) with the middle and outer entry
sums bounded by the norms of the middle and outer cuts (`midCut`, `outCut`): the middle sum of a box by `N₂²` times the norm of its
middle cut (`N₂` bounds the number of sites in the second enlargement), the outer sums by `|β||Λ|²` times the largest norm of an
outer cut.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.BoxEntries

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The middle entry sum of a matrix is at most `N₂²` times the norm of its middle cut. -/
lemma mid_sum_le (U₁ U₂ : Finset (Fin 3 → ℤ)) (Y : Matrix Λ Λ ℂ) {N₂ : ℝ}
    (hN : ((Finset.univ.filter fun x : Λ => x.1 ∈ U₂).card : ℝ) ≤ N₂) :
    ∑ p : Λ × Λ with (p.1.1 ∈ U₂ ∧ p.2.1 ∈ U₂) ∧ ¬(p.1.1 ∈ U₁ ∧ p.2.1 ∈ U₁), ‖Y p.1 p.2‖ ≤
      N₂ ^ 2 * ‖(Matrix.of (midCut U₁ U₂ (Matrix.of.symm Y)) : Matrix Λ Λ ℂ)‖ := by
  set A := Finset.univ.filter fun x : Λ => x.1 ∈ U₂ with hA
  set s := Finset.univ.filter fun p : Λ × Λ => (p.1.1 ∈ U₂ ∧ p.2.1 ∈ U₂) ∧ ¬(p.1.1 ∈ U₁ ∧ p.2.1 ∈ U₁) with hs
  have h := sum_entries_le s (Z := Matrix.of.symm Y) (Z' := midCut U₁ U₂ (Matrix.of.symm Y)) fun p hp =>
    midCut_apply _ (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hp).2.2
  have hsub : s ⊆ A ×ˢ A := fun p hp => by
    have h2 := (Finset.mem_filter.1 hp).2.1
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2.2⟩⟩
  have hc : (s.card : ℝ) ≤ N₂ ^ 2 := by
    have h1 : (s.card : ℝ) ≤ (A.card : ℝ) * A.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_product] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    nlinarith
  refine h.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

/-- The outer entry sum of a matrix is at most `|Λ|²` times the norm of its outer cut. -/
lemma out_sum_le (U₂ : Finset (Fin 3 → ℤ)) (Y : Matrix Λ Λ ℂ) :
    ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ ∧ p.2.1 ∈ U₂), ‖Y p.1 p.2‖ ≤
      (Fintype.card Λ : ℝ) ^ 2 * ‖(Matrix.of (outCut U₂ (Matrix.of.symm Y)) : Matrix Λ Λ ℂ)‖ := by
  have h := sum_entries_le (Finset.univ.filter fun p : Λ × Λ => ¬(p.1.1 ∈ U₂ ∧ p.2.1 ∈ U₂)) (Z := Matrix.of.symm Y)
    (Z' := outCut U₂ (Matrix.of.symm Y)) fun p hp => outCut_apply _ (Finset.mem_filter.1 hp).2
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 := Finset.card_filter_le (Finset.univ : Finset (Λ × Λ)) fun p : Λ × Λ => ¬(p.1.1 ∈ U₂ ∧ p.2.1 ∈ U₂)
  rw [Finset.card_univ, Fintype.card_prod] at h1
  rw [sq]
  exact_mod_cast h1

/-- **Step 4**: the relative norm of a sum of box increments with zero sums from the norms of the increments and of their
middle and outer cuts. -/
theorem relNorm_boxes_of_cuts (hEnt : QD.M2Entries.Stmt) (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
    ∀ τ η h₀ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ η → 0 < h₀ → h₀ ≤ heightLength τ η →
    ∀ (β : Type) [Fintype β] (Y : β → Matrix Λ Λ ℂ), (∀ b, HasZeroSums (Y b)) →
    ∀ (U₁ U₂ : β → Finset (Fin 3 → ℤ)) (o : β → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
      (∀ b, U₁ b ⊆ U₂ b ∧ (o b).1 ∈ U₁ b) →
      (∀ b, IsBoxWithSidesAtMost n₁ (U₁ b) ∧ IsBoxWithSidesAtMost n₂ (U₂ b)) →
      HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → h₀ ≤ n₁ → n₁ ≤ n₂ →
    ∀ N₂ ε₀ e₁ e₂ : ℝ, (∀ b, ((Finset.univ.filter fun x : Λ => x.1 ∈ U₂ b).card : ℝ) ≤ N₂) → 0 ≤ ε₀ → 0 ≤ e₁ →
      (∀ b, ‖Y b‖ ≤ ε₀) →
      (∀ b, ‖(Matrix.of (midCut (U₁ b) (U₂ b) (Matrix.of.symm (Y b))) : Matrix Λ Λ ℂ)‖ ≤ e₁) →
      (∀ b, ‖(Matrix.of (outCut (U₂ b) (Matrix.of.symm (Y b))) : Matrix Λ Λ ℂ)‖ ≤ e₂) →
      relNorm (energyForm (walkMatrix cd Λ) τ η) (∑ b, Y b) ≤
        ENNReal.ofReal (C * m₁ * (n₁ / h₀) ^ 2 * (ε₀ + N₂ ^ 2 * e₁ + Fintype.card β * Fintype.card Λ ^ 2 * e₂) +
          C * m₂ * (n₂ / h₀) ^ 2 * (N₂ ^ 2 * e₁) + C * (1 + τ * n ^ 2) * (Fintype.card β * Fintype.card Λ ^ 2 * e₂)) := by
  obtain ⟨C, hC, h⟩ := relNorm_sum_boxes_le hEnt hFl hc0 hc1
  refine ⟨C, hC, fun n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β _ Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr
    hn₁₂ N₂ ε₀ e₁ e₂ hN hε₀ he₁ h0 h1 h2 => ?_⟩
  refine h n Λ hΛ hn cd hcd hdeg τ η h₀ hτ hτ1 hη hh₀ hh₀h β Y hY U₁ U₂ o n₁ n₂ m₁ m₂ hU hbox hm₁ hm₂ hr hn₁₂ ε₀
    (N₂ ^ 2 * e₁) (Fintype.card β * Fintype.card Λ ^ 2 * e₂) hε₀ (by positivity) h0
    (fun b => (mid_sum_le (U₁ b) (U₂ b) (Y b) (hN b)).trans (mul_le_mul_of_nonneg_left (h1 b) (sq_nonneg _))) ?_
  calc ∑ b, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ b ∧ p.2.1 ∈ U₂ b), ‖Y b p.1 p.2‖
      ≤ ∑ _b : β, (Fintype.card Λ : ℝ) ^ 2 * e₂ := Finset.sum_le_sum fun b _ =>
        (out_sum_le (U₂ b) (Y b)).trans (mul_le_mul_of_nonneg_left (h2 b) (sq_nonneg _))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end QD.M6Relative
