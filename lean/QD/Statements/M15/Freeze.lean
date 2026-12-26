module

public import QD.Defs.M15.Upsilon
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 20.2 (Two profile factors before normalization): the exact statement
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff InnerProductSpace

namespace QD.Freeze

/-- **Proposition 20.2** (proof §20). Deterministic (§18).

Clause map (paper clause; Lean form; difference and reason):

* The operator: the deterministic statement concerns the Hamiltonian `H` of the paper as an operator on `𝓗`; it is stated for
  every `H : Mat M` and every Borel calculus `Φ` of the closure of `hamOp H` (`IsBorelCalculus` includes that the closure is
  self-adjoint), all functions of `H` read through `Φ`.
* "Let `ψ ∈ 𝓗`, `E ∈ ℝ` and `0 < δ' ≤ δ`. For real profiles `χ ∈ C^∞_c(ℝ)` and `f ∈ C^∞_c((-1,1))` with `∫ f² > 0`, let
  `F(λ) = χ((λ-E)/δ)`. For `t ∈ ℝ` and `r > 0`": exactly these hypotheses (`ContDiff ℝ ∞ χ`, `HasCompactSupport χ`;
  `ContDiff ℝ ∞ f`, `tsupport f ⊆ (-1,1)`, `0 < ∫ f²`).
* "the two vectors in `L²(ℝ, dλ/(δ'∫f²); 𝓗)`, `U_λ`, `W_λ`": `freezeU`, `freezeW`, the measure `freezeMeasure δ' f`.
  **Added conclusions:** `‖U_λ‖²`, `‖W_λ‖²` are integrable for that measure (the vectors are in the `L²` space; otherwise the
  integrals below would be junk).
* "Then `‖U‖² = Z_H = ‖F(H)ψ‖²`": `∫ ‖U_λ‖² dλ/(δ'∫f²) = filterMass Φ χ E δ ψ`.
* (20.3) "`‖U - W‖² ≤ ‖χ'‖²_∞ (δ'/δ)² μ_ψ(E + δ supp χ + [-δ',δ'])`": `∫ ‖U_λ - W_λ‖² ≤ (sup_θ |χ'(θ)|)² (δ'/δ)²
  μ(S).toReal` for the spectral measure `μ` of `ψ` (`IsSpectralMeasureOfCalculus Φ ψ μ`, every such `μ`; it is unique), with
  `S = {E + δθ + u : θ ∈ tsupport χ, |u| ≤ δ'}`. `‖χ'‖_∞` is `⨆ θ, |deriv χ θ|` (finite: `χ'` is continuous with compact
  support).
* "If `U¹, W¹` and `U², W²` are formed in this way from `ψ₁, χ₁` and `ψ₂, χ₂`, then, with `Υ_q` as in (20.1), `q ∈ ℝ³` and
  `f̂(ω) = ∫ e^{-iωθ} f(θ) dθ`, `⟨U¹, e^{iq·x/r} U²⟩ = (δ/(2π∫f²)) ∫ |f̂(ω)|² ⟨ψ₁, Υ_q(t - ω/(r²δ')) ψ₂⟩ dω`": the same `E, δ, δ', f,
  t, r`; `⟨U¹, e^{iq·x/r}U²⟩ = ∫ ⟪U¹_λ, 𝗆_q U²_λ⟫ dλ/(δ'∫f²)` (`𝗆_q = phaseMultiplier M q r`), `Υ_q = upsilonOp Φ χ₁ χ₂ E δ r q`,
  `f̂ = fourierR f`. **Added conclusions:** both integrands are integrable.

Lean name: `s` for the paper's `ω` and `λ` (`ω` is notation under `open scoped ContDiff`).

Not vacuous: `M = 1`, `H = 0` with its calculus (evaluation at `0`), any `ψ`, `χ = f` a bump with `∫ f² > 0`.

Uses: Proposition 21.1 (Step 3 (21.7) and Step 4: the identity, `‖U‖² = Z_H`, (20.3)).

Words of the paper's proof: unitarity and the spectral theorem for `‖U_λ - W_λ‖²`; support of the window; integration of `U_λ`
against `e^{iωλ/δ'}` and vector-valued Plancherel. -/
def Stmt : Prop :=
  ∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M), UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
  ∀ (E δ δ' : ℝ), 0 < δ' → δ' ≤ δ →
  ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Set.Ioo (-1) 1 → 0 < ∫ θ, f θ ^ 2 →
  ∀ (t r : ℝ), 0 < r →
    (∀ (ψ : Hil M) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      let U := freezeU Φ χ f E δ δ' r t ψ
      let W := freezeW Φ χ f E δ δ' r t ψ
      Integrable (fun s => ‖U s‖ ^ 2) (freezeMeasure δ' f) ∧
      Integrable (fun s => ‖W s‖ ^ 2) (freezeMeasure δ' f) ∧
      ∫ s, ‖U s‖ ^ 2 ∂freezeMeasure δ' f = filterMass Φ χ E δ ψ ∧
      ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
        ∫ s, ‖U s - W s‖ ^ 2 ∂freezeMeasure δ' f ≤
          (⨆ θ, |deriv χ θ|) ^ 2 * (δ' / δ) ^ 2 *
            (μ {u | ∃ θ ∈ tsupport χ, ∃ v : ℝ, |v| ≤ δ' ∧ u = E + δ * θ + v}).toReal) ∧
    ∀ (ψ₁ ψ₂ : Hil M) (χ₁ χ₂ : ℝ → ℝ), ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → ContDiff ℝ ∞ χ₂ →
      HasCompactSupport χ₂ → ∀ q : R3,
      let lhs : ℝ → ℂ := fun s =>
        ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ s, phaseMultiplier M q r (freezeU Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ
      let rhs : ℝ → ℂ := fun s =>
        ((‖fourierR (fun θ => (f θ : ℂ)) s‖ ^ 2 : ℝ) : ℂ) *
          ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q (t - s / (r ^ 2 * δ')) ψ₂⟫_ℂ
      Integrable lhs (freezeMeasure δ' f) ∧ Integrable rhs ∧
        ∫ s, lhs s ∂freezeMeasure δ' f = ((δ / (2 * Real.pi * ∫ θ, f θ ^ 2) : ℝ) : ℂ) * ∫ s, rhs s

end QD.Freeze
