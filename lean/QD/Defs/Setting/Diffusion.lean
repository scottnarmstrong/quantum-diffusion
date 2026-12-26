module

public import QD.Defs.Setting.Boundary
public import QD.Defs.M1.Semicircle
public import QD.Defs.M1.Matrices
public import QD.Defs.M11.Response
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The limit coefficients `(a_M, ρ_M)` and the diffusion matrix `𝒟_M` (§3)

Sources: Proposition 3.6 (second assertion: "for `z = E + i r^{-2}` and
all `f₁, f₂ ∈ C^∞_c(ℝ³)`, in probability as `r → ∞`, `r^{-5} ∑_{x,y ∈ ℤ³} f₂(x/r) ‖G_{xy}(z)‖²_HS/M f₁(y/r) → ρ_M ∫ f₂ ū`, where `ū`
is the decaying solution of `-∇·a_M∇ū + v_*(E)^{-1} ρ_M ū = ρ_M f₁`"), §3.5 ((3.4): "`𝒟_M(E) := (2v_*(E)/ρ_M(E)) a_M(E)`.
By the second assertion of Proposition 3.6, it does not depend on the interval `I ∋ E` used in the construction").

**Characterized, not constructed** (R5's reading "DM"): the pair `(a_M(E), ρ_M(E))` is characterized by the
second assertion of Proposition 3.6, which determines it (§4.1: the multiplier `m(ξ) = ρ²/(ξ·aξ + ρ/v_*)` gives `ρ` from
`m(0)` and `a` from `1/m - 1/m(0)`). So `QD.AreLimitCoefficients` is that property, and `QD.IsDiffusionMatrix` says
`𝒟 = (2v_*(E)/ρ) a` for such a pair. The interval `I` does not enter: independence of `I` (§3.5) is automatic.
**Nodes:** existence (Proposition 3.6, for `M ≥ M₀(I, law)`, `E ∈ I`, conductances satisfying (C1)–(C3)) and uniqueness of the pair;
  existence and uniqueness of the decaying solution (part of Proposition 16.2, M11).

The random Hamiltonian enters through a family `Φ w` of Borel calculi of the closures of `H w` on a probability space `(Ω, P)`
given as data; statements assert `IsProbabilityMeasure P`, `IsConditionalHamiltonian M P c H` with random conductances (C1)–(C3),
and `∀ᵐ w, IsBorelCalculus (hamOp (H w)).closure (Φ w)`. The tests `f₁, f₂` are complex-valued (the stronger reading).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff

namespace QD

variable {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The rescaled sum `r^{-5} ∑_{x,y ∈ ℤ³} f₂(x/r) ‖G_{xy}(z)‖²_HS / M f₁(y/r)` of Proposition 3.6, for
the resolvent read through the calculus `Φ`. A `tsum`: for compactly supported `f₁, f₂` only finitely many terms are nonzero. -/
noncomputable def hsKernelPairing (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (z : ℂ) (r : ℝ) (f₁ f₂ : R3 → ℂ) : ℂ :=
  ((r ^ 5 : ℝ) : ℂ)⁻¹ * ∑' p : Site × Site,
    sampleScaled r f₂ p.1 * ((hsNorm (latticeResolventBlock Φ z p.1 p.2) ^ 2 / M : ℝ) : ℂ) * sampleScaled r f₁ p.2

/-- `(a, ρ)` are the limit coefficients `(a_M(E), ρ_M(E))` (second assertion of Proposition 3.6 ):
`a` is symmetric positive definite (`a_M` is within `CM^{-0.38}` of `ā_hom`), `ρ > 0`, and for all smooth compactly supported
`f₁, f₂` and the decaying solution `ū` of `-∇·a∇ū + v_*(E)^{-1}ρū = ρf₁` (`QD.IsDecayingSolution a ρ (v_*(E)⁻¹) f₁ ū`), the sum
`QD.hsKernelPairing` at `z = E + i r^{-2}` converges in `P`-probability to `ρ ∫ f₂ ū` as `r → ∞`. Statements assert `|E| < 2`
(so `v_*(E) > 0`). -/
def AreLimitCoefficients (P : Measure Ω) (Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (E : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : ℝ) : Prop :=
  a.PosDef ∧ 0 < ρ ∧
    ∀ f₁ f₂ : R3 → ℂ, ContDiff ℝ ∞ f₁ → HasCompactSupport f₁ → ContDiff ℝ ∞ f₂ → HasCompactSupport f₂ →
      ∀ u : R3 → ℂ, IsDecayingSolution a ρ ((vStarReal E : ℂ)⁻¹) f₁ u →
        TendstoInMeasure P (fun (r : ℝ) (w : Ω) =>
            hsKernelPairing (Φ w) ((E : ℂ) + ((r ^ 2 : ℝ) : ℂ)⁻¹ * Complex.I) r f₁ f₂) atTop
          (fun _ => (ρ : ℂ) * ∫ x, f₂ x * u x)

/-- `𝒟` is the diffusion matrix `𝒟_M(E) = (2v_*(E)/ρ_M(E)) a_M(E)` ((3.4), §3.5), for limit coefficients
`(a_M(E), ρ_M(E))` characterized by `QD.AreLimitCoefficients`. -/
def IsDiffusionMatrix (P : Measure Ω) (Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (E : ℝ) (𝒟 : Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  ∃ a ρ, AreLimitCoefficients P Φ E a ρ ∧ 𝒟 = (2 * vStarReal E / ρ) • a

end QD
