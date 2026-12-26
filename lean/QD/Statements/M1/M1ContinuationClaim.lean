module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Text claim `M1ContinuationClaim` (properties of the continuation (5.20); (5.21)): the exact statement the claims of
§5.4 (they are carried by the definition of the continuation; they are used by Lemma 5.7,
Proposition 5.9, Lemma 6.2, Lemma 6.16 ("`∂_σ𝒴_σ = 𝒴_σS𝒴_σ` by (5.21)"),
Proposition 11.1 ("with the composition rule (5.21)"), §18.3).
-/

@[expose] public section

open scoped Matrix

namespace QD.M1ContinuationClaim

/-- **Text claim `M1ContinuationClaim`**, §5.4.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`). Times `s ≤ s' ≤ s''`, `τ = 1 - s`,
`τ' = 1 - s'`; the continuation `𝒴 = continuation S (s' - s) X = (Id - (s'-s)XS)⁻¹X`.

Clause map (paper clause; Lean form; difference and reason):
* "`𝒴 := (Id - (s'-s)XS)⁻¹X = X(Id - (s'-s)SX)⁻¹` whenever the inverse exists": if `Id - δXS` is invertible
  (`δ = s' - s`, any real `δ`), then so is `Id - δSX` and `𝒴 = X(Id - δSX)⁻¹`.
* "The continuation sends `K_s` to `K_{s'}`": for semicircle values `m₁, m₂` (any complex numbers) with `λ - sS` and
  `λ - s'S` invertible: `Id - (s'-s)K_sS` is invertible and `continuation S (s'-s) K_s = K_{s'}` (`walkKernel`).
* "and preserves (5.19) with `τ'` in place of `τ`": `WardPair S τ Δ v X`, `Id - (s'-s)XS` invertible
  ⟹ `WardPair S τ' Δ v 𝒴` (any `Δ`, `v`; the identity `X(Δ𝟙 + τ'Sv) = (Id - (s'-s)XS)v` uses `S𝟙 = 𝟙` and `S = Sᵗ`).
* "Two successive continuations agree with the direct one. Indeed, for `s'' ≥ s'`, (5.21)":
  `(Id - (s'-s)XS)(Id - (s''-s')𝒴S) = Id - (s''-s)XS` when `Id - (s'-s)XS` is invertible; hence `Id - (s''-s')𝒴S` is invertible
  iff `Id - (s''-s)XS` is, and then `continuation S (s''-s') 𝒴 = continuation S (s''-s) X`.

Uses: see the module docstring; Proposition 5.9 (Step 5, telescoping by (5.21)), Corollary 5.12.

Not vacuous: `X = K_s` with `s < s'` and bulk semicircle values satisfies every hypothesis (`WalkScalarClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let S := walkMatrix c Λ
    -- the two forms of the continuation
    (∀ (δ : ℝ) (X : Matrix Λ Λ ℂ), IsUnit (1 - (δ : ℂ) • (X * cplx S)) →
      IsUnit (1 - (δ : ℂ) • (cplx S * X)) ∧ continuation S δ X = X * (1 - (δ : ℂ) • (cplx S * X))⁻¹) ∧
    -- `K_s ↦ K_{s'}`
    (∀ (s s' : ℝ) (m₁ m₂ : ℂ),
      IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) →
      IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s' : ℂ) • cplx S) →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (walkKernel S s m₁ m₂ * cplx S)) ∧
        continuation S (s' - s) (walkKernel S s m₁ m₂) = walkKernel S s' m₁ m₂) ∧
    -- preservation of (5.19)
    (∀ (s s' : ℝ) (Δ : ℂ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), WardPair S (1 - s) Δ v X →
      IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) → WardPair S (1 - s') Δ v (continuation S (s' - s) X)) ∧
    -- (5.21)
    (∀ (s s' s'' : ℝ) (X : Matrix Λ Λ ℂ), IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) →
      let Y := continuation S (s' - s) X
      (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) * (1 - ((s'' - s' : ℝ) : ℂ) • (Y * cplx S)) =
          1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S) ∧
        (IsUnit (1 - ((s'' - s' : ℝ) : ℂ) • (Y * cplx S)) ↔ IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S))) ∧
        (IsUnit (1 - ((s'' - s : ℝ) : ℂ) • (X * cplx S)) →
          continuation S (s'' - s') Y = continuation S (s'' - s) X))

end QD.M1ContinuationClaim
