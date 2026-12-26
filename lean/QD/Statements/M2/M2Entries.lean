module

public import QD.Defs.M2.Localization
public import QD.Defs.M1.Transforms

/-!
# Corollary 6.11 (Localization with small entries): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2Entries

/-- **Corollary 6.11**.

Clause map (paper clause; Lean form; difference and reason):

* "In Proposition 6.10": all of its hypotheses, verbatim (see `QD.M2Localization.Stmt`): (C3) for the field,
  the cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`; ((6.24)) for `ℰ` with `r > 0`, `c₁ > 0`; the finite family `Y`
  with both sums zero; boxes `U₁ i ⊆ U₂ i` (not required inside `Λ`), `o i ∈ U₁ i`, sides `≤ nᵢ`, overlaps `≤ mᵢ`, `r ≤ n₁ ≤ n₂`.
* "If `ℰ = ℰ_{τ,a}` with `0 < τ ≤ 1` and `a ≥ 0`": `ℰ = QD.energyForm S τ a` ((5.27)), `0 < τ ≤ 1`, `0 ≤ a`; the floor
  hypothesis is kept for this `ℰ` (the corollary is stated "in Proposition 6.10", which assumes it; it holds
  for `r ≤ τ^{-1/2}` with `c₁ = 1/2` by `M2FloorClaim`).
* "`β₁ := max_U ∑_{(x,y) ∈ (U₂×U₂)\(U₁×U₁)} |(Y_U)_{xy}|`, `β₂ := ∑_U ∑_{(x,y) ∉ U₂×U₂} |(Y_U)_{xy}|`": literally (real `⨆` over
  the finite index for the maximum).
* `C`: `∃ C` after `c_*, c₁`; the same `C` in the three terms.
* ((6.29)) `‖∑_U Y_U‖_{τ,a} ≤ C m₁ (n₁/r)² (max_U ‖Y_U‖ + β₁ + β₂) + C m₂ (n₂/r)² β₁ + C (1 + τ n²) β₂`:
  `QD.relNorm (QD.energyForm S τ a) (∑ i, Y i) ≤ ENNReal.ofReal (…)` (the right side is a finite real number: the conclusion
  asserts in particular that the relative norm is finite).

Satisfiable and not vacuous: `τ = 1`, `a = 0`, `r = 1` (floor by `M2FloorClaim`), one box `U₁ = U₂ = Λ`.

Uses: Lemma 10.7 (`ℰ = ℰ_{τ',η}`, `r = h₀`), Lemma 13.8, Lemma 14.13.

Words of the paper's proof: `M2AnchorFactsClaim` gives `‖B_U‖ ≤ 2β₁`, `‖B_U + T_U‖ ≤ 2(β₁ + β₂)`, `‖∑ T_U‖ ≤ 2β₂`; (5.31) for
the relative norm of `∑ T_U`. -/
def Stmt : Prop :=
  ∀ cstar c₁ : ℝ, 0 < cstar → cstar ≤ 1 / 12 → 0 < c₁ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (τ a r : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ a → 0 < r → IsEnergyFloor (walkMatrix c Λ) (energyForm (walkMatrix c Λ) τ a) r c₁ →
  ∀ (ι : Type) [Fintype ι] (Y : ι → Matrix Λ Λ ℂ), (∀ i, HasZeroSums (Y i)) →
  ∀ (U₁ U₂ : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
    (∀ i, U₁ i ⊆ U₂ i ∧ (o i).1 ∈ U₁ i) →
    (∀ i, IsBoxWithSidesAtMost n₁ (U₁ i) ∧ IsBoxWithSidesAtMost n₂ (U₂ i)) →
    HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → r ≤ n₁ → n₁ ≤ n₂ →
    let β₁ : ℝ := ⨆ i, ∑ p : Λ × Λ with (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i),
      ‖Y i p.1 p.2‖
    let β₂ : ℝ := ∑ i, ∑ p : Λ × Λ with ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i), ‖Y i p.1 p.2‖
    relNorm (energyForm (walkMatrix c Λ) τ a) (∑ i, Y i) ≤
      ENNReal.ofReal (C * m₁ * (n₁ / r) ^ 2 * ((⨆ i, matOpNorm (Y i)) + β₁ + β₂) + C * m₂ * (n₂ / r) ^ 2 * β₁ +
        C * (1 + τ * n ^ 2) * β₂)

end QD.M2Entries
