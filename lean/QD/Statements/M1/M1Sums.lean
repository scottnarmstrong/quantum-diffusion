module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Lemma 5.8: the exact statement

  ;
the objects §5.5.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Sums

/-- **Lemma 5.8**.

Setting (§5.2, §5.5): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`; a grid `𝒢` (a partition of `Λ`
into nonempty cells, `Finpartition Λ`) and `𝒬 = cellAverage 𝒢`; opposite signs, upper first: `z₁ = E₁ + iη`, `z₂ = E₂ - iη`,
`E₁, E₂ ∈ I = [a, b] ⊂ (-2, 2)`, `η ∈ [0, 1]`, boundary values at `η = 0`, `m₁ = msc(z₁)`, `m₂ = msc(z₂)` (as in
`QD.WalkScalarClaim.Stmt`), `Δ = specGap z₁ z₂`, `v_* = vStarPair m₁ m₂`; a time `s ∈ [0, 1]`, `τ = 1 - s`, `|Δ| + τ > 0`
. The transform `T_τ = transformT 𝒬 τ Δ v_* v` of the datum's own `v`, `C_τ = centredC S τ X T_τ`,
`C°_τ = centredCirc S τ Δ v_* X T_τ`, `‖·‖_τ` the relative norm of `ℰ_τ = energyForm S τ |Δ|`. The constant `C` depends only on
`c_*` and `I` (§5.2): `∀ c_* I, ∃ C`.

Clause map (paper clause; Lean form; difference and reason):
* "For data satisfying (5.19), both sums of `C°_τ` vanish": `WardPair S τ Δ v X → HasZeroSums C°_τ`.
* "For two such pairs, `[C_τ]𝟙 = [C_τ]ᵗ𝟙 = (α_τ τ/(Δ + τv_*)) 𝒬[v]`": `[C_τ] = C_τ(v, X) - C_τ(v', X')`, `[v] = v - v'`;
  `[C_τ] *ᵥ 𝟙` and `[C_τ]ᵀ *ᵥ 𝟙` both equal `(α_τ τ/(Δ + τv_*)) • 𝒬(v - v')`.
* "`‖[C_τ - C°_τ]‖_τ ≤ C‖𝒬[v]‖_∞`": `relNorm ℰ_τ ([C_τ - C°_τ]) ≤ C ‖𝒬(v - v')‖` (the norm of `Λ → ℂ` is the sup norm).
* "The same conclusions hold at `τ'` in (5.22)": the statement is for every time `s` and every datum with
  `WardPair S τ Δ v X`; the continued data of (5.22) satisfy `WardPair S τ' Δ v 𝒴` (`ResidualClaim`), so this clause is the
  instance at `s'` (with `|Δ| + τ' > 0`).

Uses: Lemma 6.3, Lemma 10.7 (second bound of (5.29)),
Lemma 13.8 (zero sums of `C°_τ` for the conjugate pair, and the second bound), Lemma 11.3,
  Proposition 12.3, Lemma 14.22 and Lemma 17.3 (they cite the lemma for the sums of `𝒞_τ`, which are
(5.34): the `M1TransfersumsClaim`, stated for every average with `𝒬𝟙 = 𝟙` and every `v_*`).

Not vacuous: the reference datum `(v_*𝟙, K_s)` satisfies `WardPair` (`WardPairClaim`); `C` is uniform. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C : ℝ, 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z₁ : ℂ := ⟨E₁, η⟩
    let z₂ : ℂ := ⟨E₂, -η⟩
    let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
    let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
    let Δ : ℂ := specGap z₁ z₂
    let vs : ℂ := vStarPair m₁ m₂
    let τ : ℝ := 1 - s
    0 < ‖Δ‖ + τ →
    let T : (Λ → ℂ) → Matrix Λ Λ ℂ := fun v => transformT 𝒬 τ Δ vs v
    ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), WardPair S τ Δ v X →
      HasZeroSums (centredCirc S τ Δ vs X (T v)) ∧
      ∀ (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ), WardPair S τ Δ v' X' →
        let D := centredC S τ X (T v) - centredC S τ X' (T v')
        let w : Λ → ℂ := (alphaTau τ Δ vs * τ / (Δ + τ * vs)) • (𝒬 *ᵥ (v - v'))
        D *ᵥ (fun _ => 1) = w ∧ Dᵀ *ᵥ (fun _ => 1) = w ∧
        relNorm (energyForm S τ ‖Δ‖)
            ((centredC S τ X (T v) - centredCirc S τ Δ vs X (T v)) -
              (centredC S τ X' (T v') - centredCirc S τ Δ vs X' (T v'))) ≤
          ENNReal.ofReal (C * ‖𝒬 *ᵥ (v - v')‖)

end QD.M1Sums
