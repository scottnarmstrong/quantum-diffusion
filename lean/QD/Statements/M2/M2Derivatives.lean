module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 6.16 (Derivatives in the horizon): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M2Derivatives

/-- **Lemma 6.16** (objects (6.10),
(6.11), §6.2).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field, a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`; a compact bulk
  interval `I = [a, b] ⊂ (-2, 2)` containing the real parts of the parameters, whose imaginary parts have common absolute value
  `η ∈ [0, 1]`; constants depend only on `I`, `c_*`.
* The pair (§6.2 : "an opposite-sign pair, upper first"): `z₁` with `0 ≤ Im z₁ ≤ 1`, `Im z₂ = -Im z₁`,
  `Re zᵢ ∈ I`; at `η = 0` the parameters are `E₁ + i0`, `E₂ - i0` ("upper and lower limits at `η = 0`" ).
  `msc(z₁) = QD.scStieltjes z₁` for `η > 0` and `QD.mscBoundary E₁` at `η = 0`; `msc(z₂) = QD.scStieltjes z₂` for `η > 0` and
  `conj (QD.mscBoundary E₂)` at `η = 0`. `Δ = QD.specGap z₁ z₂`, `v_* = QD.vStarPair msc(z₁) msc(z₂)`,
  `𝒬 = QD.cellAverage 𝒢` for a partition `𝒢` of `Λ`.
* "Let `(v, X)` satisfy ((5.19)) at time `s` and let `P ≥ 1`": `QD.WardPair S (1 - s) Δ v X`, `1 ≤ P`; `0 ≤ s`.
* "Suppose that for `s ≤ σ ≤ s'`, with `τ_σ = 1 - σ`, the continuation `𝒴_σ` to `σ` exists and
  `‖𝒴_σ‖ + ‖v‖_∞ + (|Δ| + τ_σ)^{-1} ≤ P`": `s ≤ s' ≤ 1`; for `σ ∈ [s, s']`: `IsUnit (1 - (σ - s) X S)` (existence; then
  `𝒴_σ = QD.continuation S (σ - s) X` is the true continuation), `0 < |Δ| + τ_σ` (presupposed by the inverse; added so that
  Lean's `0⁻¹ = 0` cannot satisfy the bound), and the bound, with `‖v‖_∞ = ⨆ₓ |vₓ|`.
* "the derivatives in `σ` of `𝒴_σ` and of `T, ℒ, C_{τ_σ}, C°_{τ_σ}` in ((6.10)) for `(v, 𝒴_σ)`, one-sided at the
  ends, are at most `CP^C` in norm": for each of the five functions of `σ`
  (`𝒴_σ`, `T = QD.transformT 𝒬 τ_σ Δ v_* v`, `ℒ = QD.transformS S T`, `QD.centredC S τ_σ 𝒴_σ T`,
  `QD.centredCirc S τ_σ Δ v_* 𝒴_σ T`) and every `σ ∈ [s, s']`, a derivative within `[s, s']` exists (entrywise; asserted, so
  no junk `deriv`) and has operator norm `≤ C P^κ`.
* "If also `‖(Id + τ_σ 𝒴_σ(Id - S))^{-1}‖ ≤ P`, the same holds for `𝓕` and `𝒞_{τ_σ}`": with `IsUnit (1 + τ_σ 𝒴_σ (1 - S))`
  (presupposed by the inverse; added) and the bound, the same for `QD.transfer S τ_σ 𝒴_σ` and `QD.comparisonC T 𝓕`.
* "The exponent is absolute": `∃ κ` first, before `I`, `c_*`; then `∃ C` depending on `I, c_*`.

Satisfiable and not vacuous: `(v, X) = (0, 0)` satisfies the Ward pair, the continuation of `0` is `0` and exists, and with
`τ_σ ≥ 1 - s' > 0` the bound holds for `P` large; the data of the walk `(v_* 𝟙, K_s)` satisfy the Ward pair for bulk parameters
(§5.4). All derivatives are asserted to exist, and every inverse read is assumed invertible.

Uses: Lemma 10.7 Step 5 ("The derivatives in the horizon … are bounded by a fixed power of `n + M` by Step 1,
`η + τ' ≥ M^{-2b}` and Lemma 6.16").

Words of the paper's proof: `|Δ + τv_*| ≥ c(|Δ| + τ)`; `∂_σ 𝒴_σ = 𝒴_σ S 𝒴_σ` ((5.21)); derivatives of `τ/d`, `α_τ`;
`𝒬` an orthogonal projection; product rule; derivative of `𝓕` through `Ξ = Id + τ𝒴_σ(Id - S)`. -/
def Stmt : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 ≤ z₁.im → z₁.im ≤ 1 → z₂.im = -z₁.im →
  ∀ (𝒢 : Finpartition Λ) (s s' P : ℝ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
    let S := walkMatrix c Λ
    let m₁ : ℂ := if 0 < z₁.im then scStieltjes z₁ else mscBoundary z₁.re
    let m₂ : ℂ := if 0 < z₁.im then scStieltjes z₂ else conj (mscBoundary z₂.re)
    let Δ := specGap z₁ z₂
    let vs := vStarPair m₁ m₂
    let Y : ℝ → Matrix Λ Λ ℂ := fun σ => continuation S (σ - s) X
    let T : ℝ → Matrix Λ Λ ℂ := fun σ => transformT (cellAverage 𝒢) (1 - σ) Δ vs v
    0 ≤ s → s ≤ s' → s' ≤ 1 → 1 ≤ P → WardPair S (1 - s) Δ v X →
    (∀ σ ∈ Set.Icc s s', IsUnit (1 - ((σ - s : ℝ) : ℂ) • (X * cplx S)) ∧ 0 < ‖Δ‖ + (1 - σ) ∧
      matOpNorm (Y σ) + (⨆ x, ‖v x‖) + (‖Δ‖ + (1 - σ))⁻¹ ≤ P) →
    (∀ F ∈ [Y, T, fun σ => transformS S (T σ), fun σ => centredC S (1 - σ) (Y σ) (T σ),
        fun σ => centredCirc S (1 - σ) Δ vs (Y σ) (T σ)],
      ∀ σ ∈ Set.Icc s s', ∃ D : Matrix Λ Λ ℂ,
        HasDerivWithinAt (fun t => (F t : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc s s') σ ∧
          matOpNorm D ≤ C * P ^ κ) ∧
    ((∀ σ ∈ Set.Icc s s', IsUnit (1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - cplx S))) ∧
        matOpNorm (1 + ((1 - σ : ℝ) : ℂ) • (Y σ * (1 - cplx S)))⁻¹ ≤ P) →
      ∀ F ∈ [fun σ => transfer S (1 - σ) (Y σ), fun σ => comparisonC (T σ) (transfer S (1 - σ) (Y σ))],
        ∀ σ ∈ Set.Icc s s', ∃ D : Matrix Λ Λ ℂ,
          HasDerivWithinAt (fun t => (F t : Λ → Λ → ℂ)) (D : Λ → Λ → ℂ) (Set.Icc s s') σ ∧
            matOpNorm D ≤ C * P ^ κ)

end QD.M2Derivatives
