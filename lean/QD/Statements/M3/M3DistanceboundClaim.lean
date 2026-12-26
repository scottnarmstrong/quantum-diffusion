module

public import QD.Defs.M3.Data
public import QD.Defs.M4.Setting

/-!
# Claim `M3DistanceboundClaim`: the exact statement

Source: §7.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3DistanceboundClaim

/-- **Claim `M3DistanceboundClaim`**, §7.1 ("In the uncorrected term of the distance at `s'`, the bound for
opposite signs is `Cb sup_s h²(τ + |Δ|)`, and for equal signs it is `Cb`, since the corresponding weights on the increment of `𝒴` are
`τ' + |Δ|` and `τ' + η`, respectively. The change in `gₓ` is bounded by the change of the diagonal block in (7.5)").

Clause map: an increment `I` of `h₀⁻²𝒴` with `‖I‖ ≤ b` (the conclusion of Proposition 7.1, taken here as a matrix, not as a
hypothesis about another statement) on the interval `[s_in, s']` with `h₀ ≤ h ≤ 2h₀`: opposite signs, weight `τ' + |Δ|`:
`(τ' + |Δ|)‖h₀²I‖ ≤ b h(s')²(τ' + |Δ|)`, and `h(s')²(τ' + |Δ|) ≤ 4h(t)²(τ(t) + |Δ|)` for every `t` of the interval, so the bound is
`Cb sup_s h²(τ + |Δ|)` (`C = 1` at `s = s'`, the supremum written as the value at `s'`, which is smaller); equal signs, weight `τ' + η`:
`(τ' + η)‖h₀²I‖ ≤ b` (`C = 1`). "The change in `gₓ`": for trace fields on the branch at two times and inputs,
`|g₂ₓ - g₁ₓ| ≤ ‖(G₂ - G₁)ₓₓ‖` (`gₓ = M⁻¹Tr Gₓₓ`).

Uses: Lemma 13.8, Proposition 11.5. Not vacuous: all quantities are explicit.
Words of the proof: `h₀ ≤ h(s')`, `h(s')² = (τ' + η)⁻¹`, `|Δ| ≥ 0`; the normalized trace is at most the operator norm. -/
def Stmt : Prop :=
  ∀ (η : ℝ) (Δ : ℂ) (sIn s' h₀ b : ℝ), 0 ≤ η → sIn ≤ s' → s' ≤ 1 → (η = 0 → s' < 1) → 0 < h₀ → 0 ≤ b →
    (∀ t, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (I : Matrix Λ Λ ℂ), matOpNorm I ≤ b →
      -- the uncorrected term of the distance at `s'`: the increment of `𝒴 = h₀²I` with its weights
      ((1 - s' + ‖Δ‖) * matOpNorm (((h₀ ^ 2 : ℝ) : ℂ) • I) ≤ b * (heightLength (1 - s') η ^ 2 * ((1 - s') + ‖Δ‖)) ∧
        ∀ t, sIn ≤ t → t ≤ s' → heightLength (1 - s') η ^ 2 * ((1 - s') + ‖Δ‖) ≤
          4 * (heightLength (1 - t) η ^ 2 * ((1 - t) + ‖Δ‖))) ∧
      ((1 - s' + η) * matOpNorm (((h₀ ^ 2 : ℝ) : ℂ) • I) ≤ b) ∧
  -- the change in `gₓ` is bounded by the change of the diagonal block
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H₁ H₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s₁ s₂ : ℝ) (z : ℂ)
    (g₁ g₂ : Λ → ℂ), 1 ≤ M → M4.IsStabilityBranch H₁ S s₁ z g₁ → M4.IsStabilityBranch H₂ S s₂ z g₂ →
    ∀ x : Λ, ‖g₂ x - g₁ x‖ ≤
      matOpNorm (block (shiftedResolvent H₂ S s₂ z g₂ - shiftedResolvent H₁ S s₁ z g₁) x x)

end QD.M3DistanceboundClaim
