module

public import QD.Defs.M14.Shells
public import QD.Defs.M15.Upsilon

/-!
# The time spread of a filtered preparation (Definition 22.1, §22)

Paper: (Definition 22.1):
"Let `χ ∈ C^∞_c((-1,1))` be real and nonzero, `l ∈ ℕ₀`, `x₀ ∈ ℤ³`, `E ∈ (-2,2)`, `δ > 0` and `ψ` a local preparation of radius `l`
about `x₀`. Assume that the limit `Y₀ := [Im G]_{𝖢⁺𝖢⁺}(E + i0)` exists and that `𝒟_M` is defined on `E + δ[-1,1]`. For `l ≥ 1`
with `A(E)` invertible let `w₀, …, w_{l+1}` be the shell coefficients of `ψ` at `E, δ`; for `l = 0` let `w₀ := ψ` and `w₁ := 0`.
Let `p(θ) := ∑_k θ^k w_k`, `(χp)^∧(ω) := ∑_k (θ^kχ)^∧(ω) w_k` and `𝒵 := (δ/π) ∫_ℝ χ(θ)² ⟨p(θ), Y₀ p(θ)⟩ dθ`. For `r > 0` and
`t ∈ ℝ`, if `𝒵 > 0`, let `Γ(dω) := (δ/(2π²𝒵)) ⟨(χp)^∧(ω), Y₀ (χp)^∧(ω)⟩ dω`,
`ρ_t := ∫_ℝ N(x₀/r, 2|t - ω/(r²δ)| 𝒟_M(E)) Γ(dω)`, and if `Z_H > 0`, with `Z_H` as in (1.5), let
`Π_t := (1/Z_H) ∫_{E+δ[-1,1]} N(x₀/r, 2|t| 𝒟_M(λ)) χ((λ - E)/δ)² μ_ψ(dλ)`."

Lean forms. The data `Y₀` (a matrix on the orbitals of `𝖢⁺ = shellBall x₀ (l+1)`), the diffusion matrix (`D` at `E`, or the
function `DM`), the Borel calculus `Φ` of `H` and the spectral measure `μ = μ_ψ` are characterized objects, so they are arguments
and statements assert the predicates that make them the paper's objects ("assume that the limit `Y₀` exists and that `𝒟_M` is
defined on `E + δ[-1,1]`"):
* `Y₀ = [Im G]_{𝖢⁺𝖢⁺}(E + i0)`: `QD.IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀` (`QD/Defs/Setting/Boundary.lean`;
  the index type `↥(shellBall x₀ (l + 1)) × Fin M` is the one used here);
* `D = 𝒟_M(E)`, `DM λ = 𝒟_M(λ)` for `λ ∈ E + δ[-1,1]`: `QD.IsDiffusionMatrix P Φ' E D` (`QD/Defs/Setting/Diffusion.lean`,
  for the law of the random Hamiltonian, `Φ'` its family of calculi);
* `IsBorelCalculus (hamOp H).closure Φ` and `IsSpectralMeasureOfCalculus Φ ψ μ` (`UnboundedSpectral.Defs`).

* `monomialProfile k χ θ = θ^k χ(θ)` (`χ_k`, proof of Proposition 22.2).
* `spreadCoeff H x₀ l E δ ψ k = w_k` as vectors on `𝖢⁺`: the shell coefficients for `l ≥ 1`, and `w₀ = ψ` (restricted to `𝖢⁺`),
  `w_k = 0` (`k ≥ 1`) for `l = 0`.
* `spreadPoly … θ = p(θ)`, `spreadTransform … χ ω = (χp)^∧(ω)` (with `fourierR`).
* `spreadMass … χ Y₀ = 𝒵` (the real part of `⟨p, Y₀ p⟩`, which is real for Hermitian `Y₀`).
* `spreadLaw … χ Y₀ = Γ`, a measure with density `ofReal(δ/(2π²𝒵) ⟨(χp)^∧, Y₀ (χp)^∧⟩)`.
* `spreadComparison … D r t = ρ_t = Γ.bind (ω ↦ N(x₀/r, 2|t - ω/(r²δ)| D))`.
* `mixtureComparison Φ μ χ E δ ψ x₀ DM r t = Π_t`, `Z_H = filterMass Φ χ E δ ψ`.

**Side conditions** that statements reading these must assert: `A(E)` invertible for `l ≥ 1`; `Y₀` positive semidefinite (on
Definition 22.1: `Γ` is a nonnegative measure only then; it holds where the definition is used); `𝒵 > 0` for
`Γ`, `ρ_t` (`(δ/(2π²𝒵))` is junk otherwise); `Z_H > 0` for `Π_t`; `D`, `DM(λ)` positive semidefinite, and the kernels of the two
mixtures measurable (`Measure.bind` is junk for a non-measurable kernel; `DM` Hölder on `E + δ[-1,1]` suffices for `Π_t`);
`δ > 0`, `r > 0`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix

namespace QD

variable {M : ℕ}

/-- The profile `χ_k(θ) = θ^k χ(θ)` (Definition 22.1, proof of Proposition 22.2). -/
def monomialProfile (k : ℕ) (χ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ ^ k * χ θ

/-- The coefficients `w_k` of Definition 22.1, as vectors on `𝖢⁺`: the shell coefficients of `ψ` at `E, δ` for `l ≥ 1`;
`w₀ = ψ` and `w_k = 0` for `k ≥ 1` when `l = 0`. -/
noncomputable def spreadCoeff (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (k : ℕ) :
    shellBall x₀ (l + 1) × Fin M → ℂ :=
  if l = 0 then (if k = 0 then restrictToCube (shellBall x₀ (l + 1)) ψ else 0) else shellCoeff H x₀ l E δ ψ k

/-- The polynomial `p(θ) = ∑_k θ^k w_k` of Definition 22.1. -/
noncomputable def spreadPoly (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (θ : ℝ) :
    shellBall x₀ (l + 1) × Fin M → ℂ :=
  ∑ k ∈ Finset.range (l + 2), ((θ : ℂ) ^ k) • spreadCoeff H x₀ l E δ ψ k

/-- The transform `(χp)^∧(ω) = ∑_k (θ^kχ)^∧(ω) w_k` of Definition 22.1. -/
noncomputable def spreadTransform (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ) (ω : ℝ) :
    shellBall x₀ (l + 1) × Fin M → ℂ :=
  ∑ k ∈ Finset.range (l + 2),
    fourierR (fun θ => (monomialProfile k χ θ : ℂ)) ω • spreadCoeff H x₀ l E δ ψ k

/-- **The mass** `𝒵 = (δ/π) ∫ χ(θ)² ⟨p(θ), Y₀ p(θ)⟩ dθ` of Definition 22.1, `Y₀` with `QD.IsImBoundaryMatrix`. -/
noncomputable def spreadMass (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) : ℝ :=
  δ / Real.pi * ∫ θ, χ θ ^ 2 *
    (star (spreadPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y₀ *ᵥ spreadPoly H x₀ l E δ ψ θ)).re

/-- **The time-spread law** `Γ(dω) = (δ/(2π²𝒵)) ⟨(χp)^∧(ω), Y₀ (χp)^∧(ω)⟩ dω` of Definition 22.1. -/
noncomputable def spreadLaw (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) : Measure ℝ :=
  volume.withDensity fun ω => ENNReal.ofReal
    (δ / (2 * Real.pi ^ 2 * spreadMass H x₀ l E δ ψ χ Y₀) *
      (star (spreadTransform H x₀ l E δ ψ χ ω) ⬝ᵥ (Y₀ *ᵥ spreadTransform H x₀ l E δ ψ χ ω)).re)

/-- **The comparison law** `ρ_t = ∫ N(x₀/r, 2|t - ω/(r²δ)| D) Γ(dω)` of Definition 22.1, with `D = 𝒟_M(E)`
(`QD.IsDiffusionMatrix`). -/
noncomputable def spreadComparison (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (r t : ℝ) : Measure R3 :=
  (spreadLaw H x₀ l E δ ψ χ Y₀).bind fun ω =>
    gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t - ω / (r ^ 2 * δ)|) • D)

/-- **The mixture** `Π_t = Z_H⁻¹ ∫_{E+δ[-1,1]} N(x₀/r, 2|t| 𝒟_M(λ)) χ((λ - E)/δ)² μ_ψ(dλ)` of Definition 22.1, with
`μ = μ_ψ`, `Z_H = ‖χ((H - E)/δ) ψ‖²` and `DM = 𝒟_M` (`QD.IsDiffusionMatrix` at each `λ ∈ E + δ[-1,1]`). -/
noncomputable def mixtureComparison (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (μ : Measure ℝ) (χ : ℝ → ℝ) (E δ : ℝ) (ψ : Hil M)
    (x₀ : Site) (DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (r t : ℝ) : Measure R3 :=
  (ENNReal.ofReal (filterMass Φ χ E δ ψ))⁻¹ •
    ((μ.restrict (Set.Icc (E - δ) (E + δ))).withDensity fun s => ENNReal.ofReal (χ ((s - E) / δ) ^ 2)).bind fun s =>
      gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • DM s)

end QD
