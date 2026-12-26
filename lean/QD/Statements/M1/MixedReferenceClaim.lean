module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Text claim `MixedReferenceClaim` (the complex reference transfer `ℰ^Δ_τ`): the exact statement

Source: §5.9.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.MixedReferenceClaim

/-- **Text claim `MixedReferenceClaim`**, §5.9.

Setting as in `QD.M1Exit.Stmt` (opposite signs, upper first, bulk parameters in `I = [a, b]`, `η ∈ [0, 1]`, time `s ∈ [0, 1)`,
`τ = 1 - s > 0`). Constants `c, C`: `∀ I, ∃ c C` (they depend only on `I`, like (5.8)).

Clause map (paper clause; Lean form; difference and reason):
* "The reference for the transfer at `X = K_s` … By (5.32) and `λ = 1 + Δ/v_*`, it is `ℰ^Δ_τ`" ((5.56) ):
  `IsUnit (1 + τK_s(1 - S))` (the transfer is defined; added, since `transfer` is read only there), the inverse in `ℰ^Δ_τ` exists
  (`IsUnit (1 - S + (τ + Δ/v_*))`, added: `mixedEnergy` is read only there), and `transfer S τ K_s = mixedEnergy S τ Δ v_*`.
* "Its symbol has modulus comparable to the symbol of `ℰ_τ`": for every `u ∈ [0, 1]` (a spectral value of `1 - S`):
  `c (u + |Δ|)/(u + |Δ| + τ) ≤ |(u + Δ/v_*)/(u + τ + Δ/v_*)| ≤ C (u + |Δ|)/(u + |Δ| + τ)`, and `u + τ + Δ/v_* ≠ 0`.
* Consequence used by Lemma 5.17 (Step 2 : "By (5.56) and the symbol comparison, `‖ℰ^Δ_τ‖_τ ≤ C`"):
  `relNorm (energyForm S τ |Δ|) ℰ^Δ_τ ≤ C`, for the walk of a box under (C3).

Uses: Lemma 5.17, Lemma 14.23 (the same symbols).

Not vacuous: bulk parameters exist; every matrix inverse read is asserted to exist. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s : ℝ, 0 ≤ s → s < 1 →
    let z₁ : ℂ := ⟨E₁, η⟩
    let z₂ : ℂ := ⟨E₂, -η⟩
    let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
    let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
    let Δ : ℂ := specGap z₁ z₂
    let vs : ℂ := vStarPair m₁ m₂
    let τ : ℝ := 1 - s
    -- the symbol comparison
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (u : ℂ) + τ + Δ / vs ≠ 0 ∧
      c * ((u + ‖Δ‖) / (u + ‖Δ‖ + τ)) ≤ ‖((u : ℂ) + Δ / vs) / ((u : ℂ) + τ + Δ / vs)‖ ∧
      ‖((u : ℂ) + Δ / vs) / ((u : ℂ) + τ + Δ / vs)‖ ≤ C * ((u + ‖Δ‖) / (u + ‖Δ‖ + τ))) ∧
    -- the walk of a box under (C3)
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      let S := walkMatrix cf Λ
      let K := walkKernel S s m₁ m₂
      IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
        IsUnit (1 + (τ : ℂ) • (K * (1 - cplx S))) ∧
        IsUnit (1 - cplx S + ((τ : ℂ) + Δ / vs) • (1 : Matrix Λ Λ ℂ)) ∧
        transfer S τ K = mixedEnergy S τ Δ vs ∧
        relNorm (energyForm S τ ‖Δ‖) (mixedEnergy S τ Δ vs) ≤ ENNReal.ofReal C

end QD.MixedReferenceClaim
