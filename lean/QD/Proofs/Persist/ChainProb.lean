module

public import QD.Proofs.Persist.PieceTimes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Persistence: one normalized test across all the pieces

Proposition 8.11 (Step 2, (8.32): "Integrating, adding the jumps at the corrections,
each multiplied by a ratio `Ξ_s/Ξ_{s'} ≤ 1`") and (Step 4, the union over the pieces). On each piece `[t_j, t_{j+1}]`
between the corrections the normalized test satisfies, outside an event of conditional probability `ε`, the damped
comparison from `t_j` (the value before the jump at a correction `t_{j+1}`: `Ypc`). Chaining the pieces
(`QD.Persist.chain_det`), outside the union of these events (probability `≤ (|T| + 1) ε`), at every time `t ≤ τ`:
`Y_t ≤ (Ξ_{s_in}/Ξ_t) Y_{s_in} + c_f (1 - Ξ_{s_in}/Ξ_t) + (F_t - F_{s_in}) + 2x(|T| + 1) + ∑_{u ∈ T, u ≤ t} |ΔY_u|`.
-/

public section

open Finset
open scoped NNReal

namespace QD.Persist

/-- The algebra of one step of the chain. -/
lemma chain_step {ρ' ρa ρs Y0 Ya Ys rest cf E : ℝ} (h0 : 0 ≤ ρ') (h1 : ρ' ≤ 1) (hρ : ρ' * ρa = ρs)
    (hrest : 0 ≤ rest) (hYa : Ya ≤ ρa * Y0 + cf * (1 - ρa) + rest) (hYs : Ys ≤ ρ' * Ya + cf * (1 - ρ') + E) :
    Ys ≤ ρs * Y0 + cf * (1 - ρs) + rest + E := by
  have hm := mul_le_mul_of_nonneg_left hYa h0
  have e : ρ' * (ρa * Y0 + cf * (1 - ρa) + rest) = ρs * Y0 + cf * (ρ' - ρs) + ρ' * rest := by
    rw [← hρ]; ring
  have hr : ρ' * rest ≤ rest := by nlinarith
  linarith

/-- **The chain across the pieces, for one path.** -/
lemma chain_det {t : ℕ → ℝ≥0} (ht : Monotone t) {K : ℕ} {ξ : ℝ → ℝ}
    (hξ0 : ∀ s : ℝ≥0, t 0 ≤ s → s ≤ t K → 0 < ξ s)
    (hξ : ∀ s s' : ℝ≥0, t 0 ≤ s → s ≤ s' → s' ≤ t K → ξ s ≤ ξ s') {Y Ypc D : ℝ≥0 → ℝ} (hD0 : ∀ u, 0 ≤ D u)
    (hYD : ∀ u, Y u ≤ Ypc u + D u) {F : ℝ → ℝ} (hF : Monotone F) {cf x τ : ℝ} (hx : 0 ≤ x)
    (hpiece : ∀ j < K, ∀ s : ℝ≥0, t j < s → s ≤ t (j + 1) → (s : ℝ) ≤ τ →
      Ypc s ≤ ξ (t j) / ξ s * Y (t j) + cf * (1 - ξ (t j) / ξ s) + (F s - F (t j)) + 2 * x) :
    (∀ j ≤ K, (t j : ℝ) ≤ τ → Y (t j) ≤ ξ (t 0) / ξ (t j) * Y (t 0) + cf * (1 - ξ (t 0) / ξ (t j)) +
      ((F (t j) - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1)))) ∧
    (∀ j < K, ∀ s : ℝ≥0, t j < s → s ≤ t (j + 1) → (s : ℝ) ≤ τ →
      Y s ≤ ξ (t 0) / ξ s * Y (t 0) + cf * (1 - ξ (t 0) / ξ s) +
        ((F s - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1))) + (2 * x + D s)) := by
  -- the step from the start of a piece to a time of it
  have hstep : ∀ j < K, (t j : ℝ) ≤ τ → Y (t j) ≤ ξ (t 0) / ξ (t j) * Y (t 0) + cf * (1 - ξ (t 0) / ξ (t j)) +
      ((F (t j) - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1))) →
      ∀ s : ℝ≥0, t j < s → s ≤ t (j + 1) → (s : ℝ) ≤ τ →
      Y s ≤ ξ (t 0) / ξ s * Y (t 0) + cf * (1 - ξ (t 0) / ξ s) +
        ((F s - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1))) + (2 * x + D s) := by
    intro j hj _ hYa s h1 h2 h3
    have h0j : t 0 ≤ t j := ht (Nat.zero_le j)
    have hjK : t (j + 1) ≤ t K := ht (by omega)
    have hξs := hξ0 s (h0j.trans h1.le) (h2.trans hjK)
    have hξj := hξ0 (t j) h0j (h1.le.trans (h2.trans hjK))
    have hρ0 : 0 ≤ ξ (t j) / ξ s := (div_pos hξj hξs).le
    have hρ1 : ξ (t j) / ξ s ≤ 1 := (div_le_one hξs).2 (hξ _ _ h0j h1.le (h2.trans hjK))
    have hρ : ξ (t j) / ξ s * (ξ (t 0) / ξ (t j)) = ξ (t 0) / ξ s := by
      rw [div_mul_div_comm, mul_comm (ξ (t j)) (ξ (t 0)), mul_div_mul_right _ _ hξj.ne']
    have hrest : 0 ≤ (F (t j) - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1)) := by
      have := hF (NNReal.coe_le_coe.2 h0j)
      have := sum_nonneg fun i (_ : i ∈ range j) => hD0 (t (i + 1))
      positivity
    have hYs : Y s ≤ ξ (t j) / ξ s * Y (t j) + cf * (1 - ξ (t j) / ξ s) + ((F s - F (t j)) + 2 * x + D s) := by
      have := hpiece j hj s h1 h2 h3
      have := hYD s
      linarith
    have key := chain_step hρ0 hρ1 hρ hrest hYa hYs
    linarith
  have hstart : ∀ j ≤ K, (t j : ℝ) ≤ τ → Y (t j) ≤ ξ (t 0) / ξ (t j) * Y (t 0) + cf * (1 - ξ (t 0) / ξ (t j)) +
      ((F (t j) - F (t 0)) + 2 * x * j + ∑ i ∈ range j, D (t (i + 1))) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      simp only [sub_self, Nat.cast_zero, mul_zero, range_zero, sum_empty, add_zero]
      have h := hξ0 (t 0) le_rfl (ht (Nat.zero_le K))
      rw [div_self h.ne', one_mul, sub_self, mul_zero, add_zero]
    | succ j ih =>
      intro hj hτ
      have hjK : j < K := by omega
      have hτj : (t j : ℝ) ≤ τ := (NNReal.coe_le_coe.2 (ht (Nat.le_succ j))).trans hτ
      have hYa := ih hjK.le hτj
      have hD1 := hD0 (t (j + 1))
      rw [sum_range_succ]
      push_cast
      rcases (ht (Nat.le_succ j)).lt_or_eq with hlt | heq
      · have := hstep j hjK hτj hYa (t (j + 1)) hlt le_rfl hτ
        linarith
      · rw [← heq] at hD1 ⊢
        nlinarith
  exact ⟨hstart, fun j hj s h1 h2 h3 =>
    hstep j hj ((NNReal.coe_le_coe.2 h1.le).trans h3) (hstart j hj.le ((NNReal.coe_le_coe.2 h1.le).trans h3)) s h1 h2 h3⟩

end QD.Persist
