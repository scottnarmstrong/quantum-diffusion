module

public import QD.Defs.M17.Filters
public import QD.Defs.M15.Upsilon

/-!
# Lemma 21.2 (Time inversion): the exact statement
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ContDiff

namespace QD.M16Inversion

/-- **Lemma 21.2** (notation §21.2; proof Lemma 21.2).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "Let `η > 0`. For a smooth compactly supported test `f` on `ℝ³`, let `Ψ_f^±(θ,θ')` denote the value of the
  resolvent average (18.2) at a point `u ∈ ℝ³` for `r²Δ = r²η ∓ (ir²δ/2)(θ - θ')`": `η > 0`, `f : R3 → ℝ` with
  `ContDiff ℝ ∞ f` and `HasCompactSupport f` (real: the tests of (18.2) and of Proposition 18.2 are real), `u : R3`;
  `Ψ_f^+ = psiPlus D f r η δ θ θ' u`, `Ψ_f^- = psiMinus D f r η δ θ θ' u` (`QD/Defs/M17/Filters.lean`). The scale `r` of
  §18 is a positive real, `0 < r`.
* The matrix `𝒟_{M,J}(E)` of (18.2) and of `h_f`: the lemma is an identity about one fixed matrix, so it is stated for every
  `D` with `D.PosSemidef` (symmetric, `ξᵀDξ ≥ 0`). **Additional hypothesis**: the paper uses
  `𝒟_{M,J}(E) ⪰ 0` (from Proposition 16.1) for the Gaussian `N(0, 2t'𝒟_{M,J}(E))` and for the Laplace transform; the user
  (Proposition 21.4)
  discharges it there. The energy `E` enters only through `D` (the parameters `E + δθ ± iη` reduce to `r²Δ`), so it is not a
  variable here.
* "`h_f(t') = (N(0, 2t'𝒟_{M,J}(E)) * f)(u)`": `heatFlow D f t' u`.
* "Let `w₁, w₂` be smooth compactly supported vector functions of `θ` with transforms `ŵ_k(ω) = ∫ e^{-iωθ} w_k(θ) dθ`": `m : ℕ`,
  `w₁ w₂ : ℝ → (Fin m → ℂ)`, `ContDiff ℝ ∞`, `HasCompactSupport`; `ŵ_k = fourierR w_k`. (The user takes `w₂ = χ₁ψ₂`,
  `w₁ = χ₂ψ₁` with values in `ℂ^M`, proof of Proposition 21.4.)
* "For every matrix `T` pairing their values, `δ > 0` and `t ∈ ℝ`": `T : Matrix (Fin m) (Fin m) ℂ`, `0 < δ`, `t : ℝ`; the pairing
  `⟨w₂, T w₁⟩` is `star w₂ ⬝ᵥ (T *ᵥ w₁)` (conjugate linear on the left).
* (21.2) "`δ²r²/(4π²) ∬ e^{ir²δt(θ'-θ)} ⟨w₂(θ'), Tw₁(θ)⟩ (Ψ_f^+ + Ψ_f^-)(θ,θ') dθ dθ' = δ/(2π²) ∫ e^{-2r²η|t-ω/(r²δ)|}
  h_f(|t - ω/(r²δ)|) ⟨ŵ₂(ω), Tŵ₁(ω)⟩ dω`": the double integral is the integral over `ℝ × ℝ` (Lebesgue measure, `p = (θ, θ')`)
  of `L`, the single integral that of `R`; equality of `(δ²r²/(4π²)) ∫ L` and `(δ/(2π²)) ∫ R`. **Added conclusions:**
  `Integrable L` (the proof: "The integrals are absolutely convergent since `η > 0`", proof of Lemma 21.2) and `Integrable R`, so
  that neither
  side is a junk value.

Lean name: `ϖ` for the paper's `ω` (`ω` is notation under `open scoped ContDiff`).

Not vacuous: all hypotheses hold with `D = 1`, `f = 0`, `w₁ = w₂ = 0`, `T = 0`, `r = η = δ = 1`.

Uses: Proposition 21.4 (at `u = x/r`, `w₂ = χ₁ψ₂`, `w₁ = χ₂ψ₁`, `T` the block `[Im G^∞]_{xy}(E+i0)`, `D = 𝒟_{M,J}(E)`; it needs
the identity and that both sides are finite).

Words of the paper's proof: Laplace transform of the heat flow `Ψ_f^± = 2∫₀^∞ e^{-2r²ηt' ± ir²δ(θ-θ')t'} h_f(t') dt'` (Fourier
multiplier); absolute convergence for `η > 0`; integration in `θ, θ'` gives the transforms at `ω = r²δ(t ∓ t')`; change of
variables. -/
def Stmt : Prop :=
  ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.PosSemidef →
  ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ r η : ℝ, 0 < r → 0 < η → ∀ u : R3,
  ∀ (m : ℕ) (w₁ w₂ : ℝ → (Fin m → ℂ)), ContDiff ℝ ∞ w₁ → HasCompactSupport w₁ → ContDiff ℝ ∞ w₂ →
    HasCompactSupport w₂ →
  ∀ (T : Matrix (Fin m) (Fin m) ℂ) (δ t : ℝ), 0 < δ →
    let L : ℝ × ℝ → ℂ := fun p =>
      cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) * (star (w₂ p.2) ⬝ᵥ (T *ᵥ w₁ p.1)) *
        (psiPlus D f r η δ p.1 p.2 u + psiMinus D f r η δ p.1 p.2 u)
    let s : ℝ → ℝ := fun ϖ => |t - ϖ / (r ^ 2 * δ)|
    let R : ℝ → ℂ := fun ϖ =>
      ((Real.exp (-(2 * r ^ 2 * η * s ϖ)) * heatFlow D f (s ϖ) u : ℝ) : ℂ) *
        (star (fourierR w₂ ϖ) ⬝ᵥ (T *ᵥ fourierR w₁ ϖ))
    Integrable L ∧ Integrable R ∧
      ((δ ^ 2 * r ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ p, L p = ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ ϖ, R ϖ

end QD.M16Inversion
