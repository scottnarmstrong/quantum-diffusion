module

public import QD.Defs.M16.Spread
public import QD.Defs.Observables.Laws

/-!
# Lemma 22.3 (Lemma 22.4, The time spread): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.M16Spread

/-- **Lemma 22.3** (Definition 22.1; proof Lemma 22.4).

Quantifier order: `∀ χ l p Dmax, ∃ C, ∀ M H Φ x₀ E δ ψ Y₀ D r t`.

Clause map (paper clause; Lean form; difference and reason):

* "the data of Definition 22.1": `χ` real with `ContDiff ℝ ∞ χ`, `tsupport χ ⊆ (-1,1)`, `χ ≠ 0` (the convention of
  `RandomLocal`); `l : ℕ`; `x₀ : Site`; `E ∈ (-2,2)`; `0 < δ`; `IsLocalPreparation M l x₀ ψ`. The operator `H` of §22 is a
  realization of the model: a matrix `H : Mat M` with `IsShellSetting H` (Hermitian, nearest neighbour, essentially
  self-adjoint; Definition 19.1, used by the shell coefficients) and `Φ` its Borel calculus
  (`IsBorelCalculus (hamOp H).closure Φ`).
  "Assume that the limit `Y₀ = [Im G]_{𝖢⁺𝖢⁺}(E+i0)` exists": `IsImBoundaryMatrix Φ E (shellBall x₀ (l+1)) Y₀` (this makes `Y₀`
  positive semidefinite, as a limit of `Im G(E+iη)`; nothing further is assumed). "For `l ≥ 1` with `A(E)` invertible":
  `1 ≤ l → IsUnit (ballMatrix H x₀ l E)` (for `l = 0`, `w₀ = ψ`, `w₁ = 0` is built into `spreadCoeff`).
* "`𝒟_M` defined on `E + δ[-1,1]`": only `𝒟_M(E)` enters `ρ_t`. **Reading:** the lemma is stated for every symmetric `D` with
  `0 ⪯ D ⪯ Dmax·Id` (`IsLoewnerBetween 0 Dmax D`), `Dmax` quantified before `C`. The proof (proof of Lemma 22.4) uses only "the
  upper bound on
  `𝒟_M(E)` from (16.4) and Proposition 17.2"; the users discharge `D = 𝒟_M(E)` with it (the range (17.13) gives `Dmax = 2`).
  The paper's "constants do not depend on `M`, the preparation, `E` or `Y₀`" is the order: `M, H, Φ, x₀, E, δ, ψ, Y₀, D, r, t`
  after `C`.
* "satisfy `𝒵 > 0`": `0 < spreadMass H x₀ l E δ ψ χ Y₀`.
* "Then `Γ` is a probability measure": `IsProbabilityMeasure (spreadLaw …)`.
* "`∫|ω|^p dΓ ≤ C(χ,l,p)` for every `p ≥ 0`": `p` quantified before `C`; `Integrable (|ω|^p) Γ` (against junk) and the
  bound.
* "For `p > 0` the measure `ρ_t` has moment of order `p` at most (22.1)": for `0 < p`, `ρ_t = spreadComparison … D r t`
  is a probability measure (`Measure.bind` with a non-measurable kernel is `0`, a junk value), `‖x‖^p` is integrable,
  and `∫ ‖x‖^p dρ_t ≤ C (‖x₀/r‖^p + |t|^{p/2} + (r²δ)^{-p/2})`; `r > 0`, `t ∈ ℝ` (Definition 22.1 "For `r > 0` and `t ∈ ℝ`").
* "There is a coupling of `ρ_t` with `δ_{x₀/r} * N(0, 2|t|𝒟_M(E))` for which the `p`th moment of the distance is at most
  `C(χ,l,p)(r²δ)^{-p/2}`": for `0 < p`, `∃ π` on `R3 × R3` with marginals `ρ_t` and `gaussianLaw (x₀/r) (2|t| D)`, `‖x - y‖^p`
  integrable and `∫ ‖x - y‖^p dπ ≤ C (r²δ)^{-p/2}`. The same `C` for the three bounds (the paper's `C(χ,l,p)`).

Not vacuous: the hypotheses hold for `M = 1`, `l = 0`, `H` the nearest-neighbour Laplacian `(Hψ)(x) = ∑_{|y-x|₁=1} ψ(y)`
(spectrum `[-6, 6]`), `E = 0`, `ψ` the basis vector at `x₀`: the boundary value `Im G_{x₀x₀}(0+i0)` exists and is positive
(the density of states of the cubic lattice at `0`), so `𝒵 = (δ/π)(∫χ²) Im G_{x₀x₀}(i0) > 0`; `D = 0`, `Dmax = 0`. (Lean
names: `s` for the paper's `ω`, which is notation under `open scoped ContDiff`.)

Uses: Proposition 22.2 (`Γ` a probability measure with moments, the moment bound and the coupling), Proposition 3.8
(§22.2: `ρ_t` and its coupling with `N(x₀/r, 2|t|𝒟_M(E))`), Lemma 22.6 (moments of `ρ_t`).

Words of the paper's proof: the Gram matrix of `1, θ, …, θ^{l+1}` for the weight `χ²` (22.2); Parseval for `Y₀^{1/2}χp`;
rapid decay of the transforms of `θ^kχ`; coupling through one standard Gaussian vector and `|√|t - ω/(r²δ)| - √|t|| ≤
√(|ω|/(r²δ))`. -/
def Stmt : Prop :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∀ (l : ℕ) (p Dmax : ℝ), 0 ≤ p →
  ∃ C : ℝ, ∀ (M : ℕ) (H : Mat M) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M),
    IsShellSetting H → UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
  ∀ (x₀ : Site) (E δ : ℝ) (ψ : Hil M), E ∈ Set.Ioo (-2 : ℝ) 2 → 0 < δ → IsLocalPreparation M l x₀ ψ →
  ∀ Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ,
    IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀ → (1 ≤ l → IsUnit (ballMatrix H x₀ l (E : ℂ))) →
  ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.IsSymm → IsLoewnerBetween 0 Dmax D →
    0 < spreadMass H x₀ l E δ ψ χ Y₀ →
    let Γ := spreadLaw H x₀ l E δ ψ χ Y₀
    IsProbabilityMeasure Γ ∧
    Integrable (fun s : ℝ => |s| ^ p) Γ ∧ ∫ s, |s| ^ p ∂Γ ≤ C ∧
    ∀ r t : ℝ, 0 < r → 0 < p →
      let ρ := spreadComparison H x₀ l E δ ψ χ Y₀ D r t
      IsProbabilityMeasure ρ ∧
      Integrable (fun x : R3 => ‖x‖ ^ p) ρ ∧
      ∫ x, ‖x‖ ^ p ∂ρ ≤ C * (‖r⁻¹ • Site.toE x₀‖ ^ p + |t| ^ (p / 2) + (r ^ 2 * δ) ^ (-(p / 2))) ∧
      ∃ π : Measure (R3 × R3), π.map Prod.fst = ρ ∧
        π.map Prod.snd = gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D) ∧
        Integrable (fun q : R3 × R3 => ‖q.1 - q.2‖ ^ p) π ∧
        ∫ q, ‖q.1 - q.2‖ ^ p ∂π ≤ C * (r ^ 2 * δ) ^ (-(p / 2))

end QD.M16Spread
