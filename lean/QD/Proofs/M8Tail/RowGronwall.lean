module

public import QD.Proofs.M8Tail.WeightedGronwall
public import QD.Proofs.M8Tail.RowBounds

/-!
# Grönwall with the Ward rate (proof of Lemma 13.9)

"Apply Gronwall's inequality ... The factor is at most `(h̃(s')/h̃(s₁))⁴`." `row_gronwall`: for `Δ_t = F_t + ∫_{t₀}^t A_sΔ_s`
on `[t₀, t₁]`, `t₁ < 1`, with `|F_t| ≤ mw` and the weighted row sums `∑ₓ|A_s|_{yx}wₓ ≤ 2(1 - s)⁻¹w_y` of `ward_weight_row`,
`|Δ_t| ≤ m((1 - t₀)/(1 - t))²w = m(h̃(t)/h̃(t₀))⁴w` (`weighted_gronwall` with `rate t₁`, `gronwall_factor`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ]

theorem row_gronwall {Δ F : ℝ → σ → ℂ} {A : ℝ → Matrix σ σ ℂ} {w : σ → ℝ} (hw : ∀ y, 0 < w y) {t₀ t₁ m B : ℝ}
    (hm : 0 ≤ m) (ht₁ : t₁ < 1) (hΔi : IntervalIntegrable Δ volume t₀ t₁)
    (hAΔ : IntervalIntegrable (fun s => A s *ᵥ Δ s) volume t₀ t₁)
    (hB : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, ‖Δ s y‖ ≤ B * w y)
    (heq : ∀ t ∈ Set.Icc t₀ t₁, Δ t = F t + ∫ s in t₀..t, A s *ᵥ Δ s)
    (hF : ∀ t ∈ Set.Icc t₀ t₁, ∀ y, ‖F t y‖ ≤ m * w y)
    (hA : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, ∑ x, ‖A s y x‖ * w x ≤ 2 / (1 - s) * w y) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ y, ‖Δ t y‖ ≤ m * ((1 - t₀) / (1 - t)) ^ 2 * w y := by
  have hA' : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, ∑ x, ‖A s y x‖ * w x ≤ rate t₁ s * w y := by
    intro s hs y
    rw [rate, min_eq_left hs.2, ← div_eq_mul_inv]
    exact hA s hs y
  intro t ht y
  have h := weighted_gronwall hw (continuous_rate ht₁) (rate_nonneg ht₁) hm hΔi hAΔ hB heq hF hA' t ht y
  rwa [gronwall_factor ht₁ ht.1 ht.2] at h

end QD.M8Tail
