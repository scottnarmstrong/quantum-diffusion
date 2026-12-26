module

public import QD.Defs.M9.Scalar

/-!
# Claim `M9NormalizedClaim` (the normalized scalar shift): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9NormalizedClaim

/-- **Claim `M9NormalizedClaim`**, §14.3: "`E_* + iη_* := z_*/√s_J`, `|E_* - E| ≤ C_bulk J^{-2}`,
`η_* ≍ J^{-2}`. We fix `C_bulk` … large enough for the bound on `|E_* - E|`. Thus `E_* ∈ I_i` for every `i < j`. Dividing
`H^Λ_{s_J}` by `√s_J` gives the time-one law and `G⁰` is `s_J^{-1/2}` times the corresponding inverse."

Clause map: `E_* + iη_* = QD.normalizedShift J E`; "`C_bulk` large enough": `∃ Cbulk₀ ∀ C_bulk ≥ Cbulk₀` after the interval;
`η_* ≍ J^{-2}`: `∃ c₁ C₁ > 0`, `c₁J^{-2} ≤ η_* ≤ C₁J^{-2}`; the bound on `|E_* - E|` is `C_bulk J^{-2}` as printed; `B > 1`,
`∃ M₀ ∀ M ≥ M₀` (large `J`), every level `j ≥ 1`, `E ∈ I_j`; "`E_* ∈ I_i` for every `i < j`"; the resolvent identity
`G⁰ = s_J^{-1/2}(s_J^{-1/2}H - E_* - iη_*)⁻¹` for every Hermitian `H` (the matrix form of the last sentence; the law
statement is §3.1). Not vacuous: the bulk interval and levels exist.
Uses: Lemma 14.5, Lemma 14.4, Lemma 14.8, `M9CountstepClaim`. Words: `msc` bounded in the bulk, `s_J = 1 - J^{-2}`. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ Cbulk₀ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ Cbulk : ℝ, Cbulk₀ ≤ Cbulk → ∀ B : ℝ, 1 < B →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, 1 ≤ j →
    let J := lengthJ M B j
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M B Cbulk j →
    let z := normalizedShift J E
    |z.re - E| ≤ Cbulk * J ^ (-2 : ℝ) ∧ c₁ * J ^ (-2 : ℝ) ≤ z.im ∧ z.im ≤ C₁ * J ^ (-2 : ℝ) ∧
    (∀ i < j, z.re ∈ intervalJ (Set.Icc a b) M B Cbulk i) ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M' : ℕ) (H : Matrix (Λ × Fin M') (Λ × Fin M') ℂ), H.IsHermitian →
      scalarResolvent J E H =
        (((Real.sqrt (timeOf J))⁻¹ : ℝ) : ℂ) • matResolvent ((((Real.sqrt (timeOf J))⁻¹ : ℝ) : ℂ) • H) z

end QD.M9NormalizedClaim
