module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Localization

/-!
# Text claim `M1FloorClaim` ((5.30) and the comparison of the energies at two times): the exact statement

Source: §5.5.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M1FloorClaim

/-- **Text claim `M1FloorClaim`**, §5.5.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`). The energy `ℰ_{τ,a} = energyForm S τ a`
((5.27) with `a` in place of `|Δ|`); `η ≥ 0`, `h = (τ + η)^{-1/2}` (`heightLength`).

Clause map (paper clause; Lean form; difference and reason):
* "The eigenvalue corresponding to `u ∈ [0, 1]` of `Id - S` is `(u + |Δ|)/(u + |Δ| + τ)`. It increases with `|Δ|`, and `|Δ| ≥ η`":
  the hypotheses `a ≥ η ≥ 0` (`a = |Δ|`), `τ ≥ 0`, `τ + η > 0`.
* "if `h₀ ≤ h ≤ 2h₀`, the spectral theorem gives `ℰ_τ ⪰ ½ min{Id, h₀²(Id - S)}`, `ℰ_τ ⪰ ηh²Id`" ((5.30)): the first as
  `IsEnergyFloor S ℰ_{τ,a} h₀ (1/2)` ((6.24) predicate: `ℰ` is a function of `Id - S` and the lower bound holds);
  only `0 < h₀ ≤ h` is needed (the upper restriction `h ≤ 2h₀` is not used by the floor; dropping it strengthens the claim), and
  the second as `PosSemidef (ℰ - ηh² Id)`. Added: the inverse in `ℰ_{τ,a}` exists.
  This includes the form of §6.6 ("`ℰ_{τ,a}`, with `a ≥ 0` and `τ > 0`, satisfies (6.24) with `c₁ = 1/2` and every
  `r ≤ τ^{-1/2}`"): the instance `η = 0`.
* "For two times in this range with `τ' ≤ τ` we have `ℰ_τ ⪯ ℰ_τ' ⪯ 4ℰ_τ`" (§6.5): `0 ≤ τ' ≤ τ`, both `h = (τ + η)^{-1/2}`
  and `h' = (τ' + η)^{-1/2}` (`τ' + η > 0`) in `[h₀, 2h₀]` (as `h' ≤ 2h`, which is what the ratio of denominators uses), same `a ≥ η`.

Uses: Lemma 13.8, Lemma 6.15 and Corollary 6.11 through (the floor with
`c₁ = 1/2`).

Not vacuous: `a = η = 0`, `τ = 1`, `h₀ = 1`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ τ η a : ℝ, 0 ≤ τ → 0 ≤ η → η ≤ a → 0 < τ + η →
    let S := walkMatrix c Λ
    let ℰ := energyForm S τ a
    let h : ℝ := heightLength τ η
    IsUnit (1 - cplx S + ((a + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)) ∧
      (∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ h → IsEnergyFloor S ℰ h₀ (1 / 2)) ∧
      (ℰ - ((η * h ^ 2 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)).PosSemidef ∧
      ∀ τ' : ℝ, 0 ≤ τ' → τ' ≤ τ → 0 < τ' + η → heightLength τ' η ≤ 2 * h →
        let ℰ' := energyForm S τ' a
        (ℰ' - ℰ).PosSemidef ∧ ((4 : ℂ) • ℰ - ℰ').PosSemidef

end QD.M1FloorClaim
