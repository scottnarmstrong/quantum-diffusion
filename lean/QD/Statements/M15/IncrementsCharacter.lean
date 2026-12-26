module

public import QD.Defs.M15.Upsilon
public import QD.Defs.Model.Conductance
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 20.5 (Increments of the position character): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace QD.IncrementsCharacter

/-- **Lemma 20.5** (standing text §20.1; proof Lemma 20.5).

Quantifier order: the law, the margin and profile
bounds, `m₂`; `∃ M₀`, `∀ M ≥ M₀`, `∃ C`; then the probability space, the filters, the vectors, the event, `𝒦`, `r`, `q`, `t, t'`.
The constant does not depend on `𝒦`, the sites, the vectors or the event (they appear explicitly in the bound).

Clause map (paper clause; Lean form; difference and reason):

* "Under (C1)–(C3) and (H)": `IsAdmissibleLaw`, the model on `(Ω, P)`, Borel calculi `Φf ω` for `P`-a.e. `ω` (every such family);
  `E` is the integral against `P`.
* "take two admissible filters as in (20.1) with `0 < δ ≤ 1`": real smooth `χ₁, χ₂` with `tsupport ⊆ [-Lb, Lb]`, derivative
  bounds `|χ_j^{(i)}| ≤ Kp` for `i ≤ 4` (the fixed profile bounds, §20.1; the proof uses (20.5) at order zero,
  `C⁴`, and Lemma 20.4), `IsAdmissibleCenter margin χ_j E δ`, `0 < δ ≤ 1`.
* "Let `ψ₁, ψ₂` be fixed unit vectors supported at `x₀, y₀`": `‖ψ_j‖ = 1`, `ψ₁ a ≠ 0 → a.1 = x₀`, `ψ₂ a ≠ 0 → a.1 = y₀`.
* "and `Ω` an event on which `‖F_j(H)ψ_j‖² ≤ 𝒦δ` for `j = 1, 2`, with `𝒦 ≥ 1`": a measurable set `Ωe` with that bound at every
  `ω ∈ Ωe` (with `Φf ω`), `1 ≤ 𝒦`.
* "For every integer `m₂ ≥ 1`, all sufficiently large `M`, `r ≥ 2`, `q ∈ ℝ³` and `t, t' ∈ ℝ`" (20.9):
  `∫_{Ωe} |⟨ψ₁, (Υ_q(t') - Υ_q(t))ψ₂⟩|^{2m₂} dP ≤ C 𝒦^{2m₂} |q|^{2m₂} |t' - t|^{m₂} √T_u`, `u = r²(t' - t)`,
  `T_u = max(|u|, δ^{-1})` (as in Lemma 20.4), `Υ = upsilonOp (Φf ω) χ₁ χ₂ E δ r`. **Added conclusion:** the integrand
  is integrable on `Ωe`.

Lean name: `w` for the sample (`ω` is notation under `open scoped ContDiff`), `Ωe` for the paper's event `Ω`.

Not vacuous: the hypotheses are satisfiable (`Ωe = ∅` is allowed, and `Ωe = univ` with `𝒦` large since `‖F_j(H)‖ ≤ sup|χ_j|`).

Uses: the proof of Proposition 20.1 (moments of the increments on the event where the masses are bounded, then
Chebyshev and a union bound).

Words of the paper's proof: the difference as `δ^{-1}⟨w₁, [Ψ_q, e^{-iuH}]w₂⟩`; replacing `e^{-iuH}` by `Φ = (e^{-iuH} -
1_{|u|δ≤1}e^{-iuE})F₀(H)`; dyadic distance cutoffs `Φ_R`; (20.10), (20.11); moments on `Ωe` and
(20.8). -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ margin Lb Kp : ℝ, 0 < margin →
  ∀ m₂ : ℕ, 1 ≤ m₂ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M),
    IsProbabilityMeasure P → P.map c = μc → IsConditionalHamiltonian M P c H →
  ∀ Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
    (∀ᵐ w ∂P, UnboundedSpectral.IsBorelCalculus (hamOp (H w)).closure (Φf w)) →
  ∀ (χ₁ χ₂ : ℝ → ℝ) (E δ : ℝ),
    ContDiff ℝ ∞ χ₁ → tsupport χ₁ ⊆ Set.Icc (-Lb) Lb → (∀ i ≤ 4, ∀ θ, |iteratedDeriv i χ₁ θ| ≤ Kp) →
    ContDiff ℝ ∞ χ₂ → tsupport χ₂ ⊆ Set.Icc (-Lb) Lb → (∀ i ≤ 4, ∀ θ, |iteratedDeriv i χ₂ θ| ≤ Kp) →
    IsAdmissibleCenter margin χ₁ E δ → IsAdmissibleCenter margin χ₂ E δ → 0 < δ → δ ≤ 1 →
  ∀ (x₀ y₀ : Site) (ψ₁ ψ₂ : Hil M), ‖ψ₁‖ = 1 → ‖ψ₂‖ = 1 → (∀ a, ψ₁ a ≠ 0 → a.1 = x₀) → (∀ a, ψ₂ a ≠ 0 → a.1 = y₀) →
  ∀ (Ωe : Set Ω) (𝒦 : ℝ), MeasurableSet Ωe → 1 ≤ 𝒦 →
    (∀ w ∈ Ωe, ‖Φf w (filterFn χ₁ E δ) ψ₁‖ ^ 2 ≤ 𝒦 * δ ∧ ‖Φf w (filterFn χ₂ E δ) ψ₂‖ ^ 2 ≤ 𝒦 * δ) →
  ∀ (r : ℝ) (q : R3) (t t' : ℝ), 2 ≤ r →
    let u : ℝ := r ^ 2 * (t' - t)
    let Tu : ℝ := max |u| δ⁻¹
    let g : Ω → ℝ := fun w =>
      ‖⟪ψ₁, (upsilonOp (Φf w) χ₁ χ₂ E δ r q t' - upsilonOp (Φf w) χ₁ χ₂ E δ r q t) ψ₂⟫_ℂ‖ ^ (2 * m₂)
    IntegrableOn g Ωe P ∧
      ∫ w in Ωe, g w ∂P ≤ C * 𝒦 ^ (2 * m₂) * ‖q‖ ^ (2 * m₂) * |t' - t| ^ m₂ * Real.sqrt Tu

end QD.IncrementsCharacter
