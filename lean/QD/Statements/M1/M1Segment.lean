module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Lemma 5.10: the exact statement

Source: (the setting
§5.7), proof Lemma 5.10.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Segment

/-- **Lemma 5.10**.

Setting (§5.2, §5.5, §5.7): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`; opposite signs, upper
first, `z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `Eᵢ ∈ I = [a, b] ⊂ (-2, 2)`, `η ∈ [0, 1]`, semicircle values `m₁, m₂` (boundary values at
`η = 0`), `Δ = specGap z₁ z₂`. Times: `τ = 1 - s > 0` (`0 ≤ s < 1`), `0 ≤ τ' ≤ τ`, `|Δ| + τ' > 0`; `ι = τ'/τ`;
`ℰ_τ = energyForm S τ |Δ|`, `‖·‖_τ = relNorm ℰ_τ`; `Υ = interpUpsilon ι ℰ_τ`, `𝒲 = interpW ι Φ Ψ` ((5.38)), for complex
site matrices `Φ, Ψ`. Constants: `∀ c_* I, ∃ c₀ C` (lists `c_*`; the bulk interval enters
through (5.8) in Step 1, which the convention allows).

Clause map (paper clause; Lean form; difference and reason):
* "Let `Φ_*` be either `C_{τ,*}` or `ℰ_τ`": `Φ_* = 1 - τK_sS` (`C_{τ,*}`, §5.5; `K_s = walkKernel S s m₁ m₂`) or
  `Φ_* = ℰ_τ`: a Boolean `ref` selects it.
* "If `‖Ψ - Id‖ + ‖Φ - Φ_*‖_τ ≤ c` for sufficiently small `c`": `ofReal ‖Ψ - 1‖ + relNorm ℰ_τ (Φ - Φ_*) ≤ ofReal c₀`.
* "then `𝒲` is invertible": `IsUnit 𝒲`.
* "`‖Υ^{1/2}𝒲⁻¹Υ^{1/2}‖ ≤ C`" ((5.39)): `relNorm Υ⁻¹ 𝒲⁻¹ ≤ C`. For positive definite `Υ`, `relNorm Υ⁻¹ Y` is
  `sup |f^*Yw| / (‖Υ^{-1/2}f‖ ‖Υ^{-1/2}w‖) = ‖Υ^{1/2}YΥ^{1/2}‖`, the paper's quantity. Added conclusions: `Υ` is invertible (so
  `Υ⁻¹` is genuine) and `ℰ_τ' = ℰ_τΥ⁻¹` (the identity stated before the lemma, §5.7, used by Step 2 and by the users).
* "For two pairs in this neighborhood of the same reference, `‖[Φ𝒲⁻¹Ψ]‖_τ' ≤ C(‖[Φ]‖_τ + ‖[Ψ]‖)`" ((5.40)): the norm
  `‖·‖_τ' = relNorm ℰ_τ'`, `ℰ_τ' = energyForm S τ' |Δ|`.

Uses: Proposition 5.9 (Step 5, `Φ = C_τ`, `Ψ = 𝒮_τᵗT_τ`), Lemma 5.14 (`Φ = 𝒞_τ`,
`Ψ = TᵗT`, `Φ_* = ℰ_τ` at a real conjugate pair: `Δ = 0`, `E₁ = E₂`, `η = 0`).

Not vacuous: `Φ = Φ_*`, `Ψ = 1` satisfies the hypothesis (distance `0`); `ℰ_τ` and `K_s` are genuine inverses in the bulk with
`|Δ| + τ' > 0` (`WalkScalarClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s s' : ℝ, 0 ≤ s → s < 1 → s ≤ s' → s' ≤ 1 →
    let S := walkMatrix c Λ
    let z₁ : ℂ := ⟨E₁, η⟩
    let z₂ : ℂ := ⟨E₂, -η⟩
    let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
    let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
    let Δ : ℂ := specGap z₁ z₂
    let τ : ℝ := 1 - s
    let τ' : ℝ := 1 - s'
    0 < ‖Δ‖ + τ' →
    let ι : ℝ := τ' / τ
    let ℰ := energyForm S τ ‖Δ‖
    let ℰ' := energyForm S τ' ‖Δ‖
    let Υ := interpUpsilon ι ℰ
    ∀ ref : Bool,
    let Φs : Matrix Λ Λ ℂ := if ref then 1 - (τ : ℂ) • (walkKernel S s m₁ m₂ * cplx S) else ℰ
    let Near : Matrix Λ Λ ℂ → Matrix Λ Λ ℂ → Prop := fun Φ Ψ =>
      ENNReal.ofReal (matOpNorm (Ψ - 1)) + relNorm ℰ (Φ - Φs) ≤ ENNReal.ofReal c₀
    IsUnit Υ ∧ ℰ' = ℰ * Υ⁻¹ ∧
      (∀ Φ Ψ : Matrix Λ Λ ℂ, Near Φ Ψ →
        IsUnit (interpW ι Φ Ψ) ∧ relNorm Υ⁻¹ (interpW ι Φ Ψ)⁻¹ ≤ ENNReal.ofReal C) ∧
      (∀ Φ Ψ Φ' Ψ' : Matrix Λ Λ ℂ, Near Φ Ψ → Near Φ' Ψ' →
        relNorm ℰ' (Φ * (interpW ι Φ Ψ)⁻¹ * Ψ - Φ' * (interpW ι Φ' Ψ')⁻¹ * Ψ') ≤
          ENNReal.ofReal C * (relNorm ℰ (Φ - Φ') + ENNReal.ofReal (matOpNorm (Ψ - Ψ'))))

end QD.M1Segment
