module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Text claim `ResidualClaim` ((5.22)): the exact statement

Source: §5.4.
-/

@[expose] public section

open scoped Matrix

namespace QD.ResidualClaim

/-- **Text claim `ResidualClaim`** ((5.22)), §5.4.

Standing assumptions of §5 as in `QD.Stability.Stmt` (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`, `H'`
Hermitian).

Clause map (paper clause; Lean form; difference and reason):
* "Replace `τS` in (5.1) by a real symmetric site matrix `Φ₀` and `(s'-s)S` in (5.20) by `Φ₁`, with
  `Φ₀ - Φ₁ = τ'S`": real matrices `Φ₀, Φ₁` with `Φ₀ᵀ = Φ₀`, `Φ₁ᵀ = Φ₁` (`IsSymm`) and `Φ₀ - Φ₁ = τ' • S` for a real `τ'`. The
  modified equation at `z`: `G = (H' - z - diag(Φ₀ g))⁻¹` with the inverse existing and `gₓ = M⁻¹ Tr(Pₓ G)` (written out, since
  `QD.SolvesShifted` has `τS` built in); the modified continuation `𝒴 = (Id - XΦ₁)⁻¹X`, `X = X(z₁, z₂) = twoRes G₁ G₂`.
* "Wherever the solutions and the inverse exist": both solutions as above and `IsUnit (1 - XΦ₁)`.
* "`𝒴(Δ𝟙 + τ'Sv) = 𝒴ᵗ(Δ𝟙 + τ'Sv) = v`": `WardPair S τ' Δ v 𝒴`, `Δ = specGap z₁ z₂`, `v = traceGap g₁ g₂`.
  As in `WardPairClaim`, stated for every two parameters (the paper's: opposite signs, upper first): the proof is algebraic.

Uses: Lemma 5.8 ("the same conclusions hold at `τ'` in (5.22)"), `M1TransfersumsClaim` (§5.6),
Lemma 6.3 (`𝒮₀ = τS - rS_b`, `𝒮₁ = (s'-s)S - rS_b`), Lemma 10.11,
Lemma 11.3.

Not vacuous: `Φ₀ = τS`, `Φ₁ = (s'-s)S` with `τ' = 1 - s'` is the unmodified case (solutions by Proposition 5.1, the inverse by
Lemma 5.7). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ Φ₀ Φ₁ : Matrix Λ Λ ℝ, Φ₀.IsSymm → Φ₁.IsSymm →
  ∀ τ' : ℝ, Φ₀ - Φ₁ = τ' • walkMatrix c Λ →
  ∀ (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ),
    let Arg : ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z g =>
      H' - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - orbDiag (cplx Φ₀ *ᵥ g)
    (IsUnit (Arg z₁ g₁) ∧ ∀ x, g₁ x = siteTrace (Arg z₁ g₁)⁻¹ x) →
    (IsUnit (Arg z₂ g₂) ∧ ∀ x, g₂ x = siteTrace (Arg z₂ g₂)⁻¹ x) →
    let X := twoRes (Arg z₁ g₁)⁻¹ (Arg z₂ g₂)⁻¹
    IsUnit (1 - X * cplx Φ₁) →
    WardPair (walkMatrix c Λ) τ' (specGap z₁ z₂) (traceGap g₁ g₂) ((1 - X * cplx Φ₁)⁻¹ * X)

end QD.ResidualClaim
