module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M6.Initial

/-!
# Claim `M9UsesClaim` (good data give initial estimates): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9UsesClaim

/-- **Claim `M9UsesClaim`**, §14.17: "The grid of the datum has cells of sides at most `3ℓ_J ≤ CJ`, as
Definition 10.2 requires. By (G5) the initial distance on it is at most `CM^{-0.41} ≤ M^{-0.40}` and the displacement errors
are at most `1/5 < 1/4`."

Clause map: for every `C_G` there is `M₀` such that for `M ≥ M₀`, a level `j`, a datum, and `H` with the unfolded `Good` (witnesses
`g`, `gZ`, the clauses (G5)–(G6) at `C_G`), the initial estimate Definition 10.2 holds at the parameters `Z` with error
`M^{-0.40}`:
`QD.M6.InitialEstimateUpper S C_pr ν₀ C_emp q₀ J (M^{-0.40}) 𝒢 Z H` (crude bounds `J^{3ν₀/4} ≤ J^{ν₀}`, excesses, distances,
same-sign error `= (τ + η)‖X - K‖`, displacement `1/5 < 1/4`); and the cells of `𝒢` have at most `3ℓ_J` sites per side (part of
`IsGridOfLevel`, not restated). `0 ≤ ν₀`. Not vacuous: as Theorem 3.3. Uses: §§15–19 through Theorem 3.3 (§14.17). -/
def Stmt : Prop :=
  ∀ (Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk : ℝ) (I : Set ℝ), 0 ≤ ν₀ → 1 < B →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, ∀ c : Cond,
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel I M B Cbulk j Λ n E 𝒢 Z →
    let S := walkMatrix c Λ
    let J := lengthJ M B j
  ∀ (aerr eerr : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ),
    H.IsHermitian → IsRangeOne H → IsPositiveBranch H S (timeOf J) E g →
    RegularClauses S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 aerr eerr H g →
    (∀ z ∈ Z, IsUpperSolution H S (timeOf J) z (gZ z)) →
    GoodClauses S Cpr ν₀ Cemp q₀ CG J E 𝒢 Z H g gZ →
    M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 Z H

end QD.M9UsesClaim
