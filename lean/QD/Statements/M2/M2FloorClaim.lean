module

public import QD.Defs.M2.Localization
public import QD.Defs.M1.Transforms

/-!
# Claim `M2FloorClaim` (the energy floor and its kernel): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2FloorClaim

/-- **Claim `M2FloorClaim`**, §6.6 (running text after (6.24)).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field (`c_* ∈ (0, 1/12]`), a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`.
* (a) "Its kernel is at most the constants": for `ℰ` with ((6.24)) (`QD.IsEnergyFloor S ℰ r c₁`, `r, c₁ > 0`), every `f`
  with `ℰ f = 0` is constant.
* (b) "When they are in the kernel, finiteness of the relative norm requires both sums of `Z` to vanish": if `ℰ 𝟙 = 0` and
  `‖Z‖_ℰ < ∞` (`QD.relNorm ℰ Z ≠ ⊤`) then `QD.HasZeroSums Z`. ("the inverse square roots are taken on `𝟙^⊥`" is a convention of
  notation, not a claim.)
* (c) "The form `ℰ_{τ,a}` of ((5.27)), with `a ≥ 0` and `τ > 0`, satisfies ((6.24)) with `c₁ = 1/2` and every
  `r ≤ τ^{-1/2}`": `QD.IsEnergyFloor S (QD.energyForm S τ a) r (1/2)` for `0 < r ≤ τ^{-1/2}` (`r > 0` is part of the floor's
  setting, §6.6).

Satisfiable and not vacuous: (c) has hypotheses met by every `τ > 0`, `a ≥ 0`, `r = τ^{-1/2}`; (a), (b) apply to the forms of (c).

Uses: Corollary 6.11 (proof: the floor for `ℰ_{τ,a}`), Lemma 6.8 (setting); also proof of Lemma 10.7 ("admissible by (5.30)").

Words of the paper's justification: `(x + a)/(x + a + τ) ≥ x/(x + τ)` for `x ≥ 0`, spectral theorem. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    -- (a) and (b)
    (∀ (ℰ : Matrix Λ Λ ℂ) (r c₁ : ℝ), 0 < r → 0 < c₁ → IsEnergyFloor (walkMatrix c Λ) ℰ r c₁ →
      (∀ f : Λ → ℂ, ℰ *ᵥ f = 0 → ∃ a : ℂ, f = fun _ => a) ∧
      (ℰ *ᵥ (fun _ => 1) = 0 → ∀ Z : Matrix Λ Λ ℂ, relNorm ℰ Z ≠ ⊤ → HasZeroSums Z)) ∧
    -- (c)
    ∀ τ a r : ℝ, 0 < τ → 0 ≤ a → 0 < r → r ≤ τ ^ (-(1 / 2 : ℝ)) →
      IsEnergyFloor (walkMatrix c Λ) (energyForm (walkMatrix c Λ) τ a) r (1 / 2)

end QD.M2FloorClaim
