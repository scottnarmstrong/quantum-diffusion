module

public import QD.Defs.Setting.Inputs

/-!
# Claim `M9SumsClaim` (zero sums at a real energy): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9SumsClaim

/-- **Claim `M9SumsClaim`**, §14.16: "By Lemma 5.8, `𝒞𝟙 = 𝒞ᵗ𝟙 = α_τTᵗ𝟙`. At a real energy these sums
vanish, and `𝒰𝟙 = 0` by (5.44) with `f = w = 𝟙`."

Clause map: standing (C3), a box `Λ`, Hermitian `H`, time `0 ≤ s < 1`, the positive branch `g` at `E`, a grid `𝒢`, the transfer
defined (`IsUnit (1 + τX⁺(1 - S))`): `𝒞⁰𝟙 = 0`, `(𝒞⁰)ᵗ𝟙 = 0`, `𝒰⁰𝟙 = 0` (`QD.realC`, `QD.realU`). The first sentence (pairs) is
Lemma 5.8, not restated. Not vacuous. Uses: Lemma 14.22 (Step 1: "The sums vanish"). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
  ∀ (s E : ℝ) (g : Λ → ℂ) (𝒢 : Finpartition Λ), 0 ≤ s → s < 1 → |E| < 2 →
    let S := walkMatrix c Λ
    IsPositiveBranch H S s E g →
    let G := shiftedResolvent H S s (E : ℂ) g
    IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) →
    realC S (cellAverage 𝒢) s E g G *ᵥ (fun _ => 1) = 0 ∧
    (realC S (cellAverage 𝒢) s E g G)ᵀ *ᵥ (fun _ => 1) = 0 ∧
    realU S (cellAverage 𝒢) s E g *ᵥ (fun _ => 1) = 0

end QD.M9SumsClaim
