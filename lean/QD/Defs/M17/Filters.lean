module

public import QD.Defs.M13.Solution
public import QD.Defs.Observables.Position

/-!
# Filters at two sites: the filtered evolution, admissible windows of Proposition 21.1, the heat flow, `Ψ_f^±` (§21)

* `filterEvolution Φ F r t`: "`F_t := e^{-ir²tH} F(H)`" for a bounded filter `F` (functions of `H` through the Borel
  calculus `Φ`); the block `(F_t^* f_r F_t)_{xy}` is then `siteBlock` of `adjoint F_t ∘ (multiplication by f_r) ∘ F_t`.
* `IsBlocksAdmissible I⁰ β r χ₁ χ₂ E δ`: "A center and a width `(E, δ)` are admissible for a pair from the list if
  `r^{-2+β} ≤ δ ≤ 1` and `E + δ(supp χ₁ ∪ supp χ₂) ⊂ I⁰`" (`supp` the closed support).
* `heatFlow D f s u` (§21.2): "`h_f(t') := (N(0, 2t'𝒟_{M,J}(E)) * f)(u)`" for `t' ≥ 0`, generic in the matrix `D` (the
  paper's `𝒟_{M,J}(E)` is characterized: D1's `QD.IsDiffusionMatrixJ`; `𝒟_M(E)` is `QD.IsDiffusionMatrix`);
  `(N * f)(u) = ∫ f(u - y) N(dy)`. The same expression gives `u_f(ω) = (N(0, 2|t - ω/(r²δ)| 𝒟_M(E)) * f)(x/r)` of Proposition 21.4
 and the heat flows of §22. **Side conditions:** `s ≥ 0` and `D` positive semidefinite (`gaussianLaw` is
  `δ_0` otherwise), `f` bounded measurable.
* `psiPlus`, `psiMinus`: "`Ψ_f^±(θ, θ')` denote the value of the resolvent average (18.2) at a point `u ∈ ℝ³`
  for `r²Δ = r²η ∓ (ir²δ/2)(θ - θ')`": `rowSolution D κ f u` at these `κ` (for `η > 0`, `Re κ = r²η > 0`), with
  `D = 𝒟_{M,J}(E)` (`QD.IsDiffusionMatrixJ`).
-/

@[expose] public section

open MeasureTheory Complex

namespace QD

variable {M : ℕ}

/-- The filtered evolution `F_t = e^{-ir²tH} F(H)` (§21). -/
noncomputable def filterEvolution (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (F : ℝ → ℂ) (r t : ℝ) : Hil M →L[ℂ] Hil M :=
  evol Φ (r ^ 2 * t) ∘L Φ F

/-- Admissible centre and width for a pair in Proposition 21.1: `r^{-2+β} ≤ δ ≤ 1` and
`E + δ(supp χ₁ ∪ supp χ₂) ⊂ I⁰`. -/
def IsBlocksAdmissible (I0 : Set ℝ) (β r : ℝ) (χ₁ χ₂ : ℝ → ℝ) (E δ : ℝ) : Prop :=
  r ^ (-2 + β) ≤ δ ∧ δ ≤ 1 ∧ ∀ θ ∈ tsupport χ₁ ∪ tsupport χ₂, E + δ * θ ∈ I0

/-- The heat flow `h_f(s) = (N(0, 2sD) * f)(u) = ∫ f(u - y) N(0, 2sD)(dy)` (§21.2). -/
noncomputable def heatFlow (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (s : ℝ) (u : R3) : ℝ :=
  ∫ y, f (u - y) ∂gaussianLaw 0 ((2 * s) • D)

/-- `Ψ_f^+(θ, θ')` at `u` (§21.2): the solution of (18.2) at `r²Δ = r²η - (ir²δ/2)(θ - θ')` (upper parameter
`E + δθ + iη`, lower `E + δθ' - iη`). -/
noncomputable def psiPlus (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (r η δ θ θ' : ℝ) (u : R3) : ℂ :=
  rowSolution D ((r ^ 2 * η : ℝ) - I * ((r ^ 2 * δ / 2 * (θ - θ') : ℝ) : ℂ)) f u

/-- `Ψ_f^-(θ, θ')` at `u` (§21.2): the solution of (18.2) at `r²Δ = r²η + (ir²δ/2)(θ - θ')` (real parts
interchanged). -/
noncomputable def psiMinus (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (r η δ θ θ' : ℝ) (u : R3) : ℂ :=
  rowSolution D ((r ^ 2 * η : ℝ) + I * ((r ^ 2 * δ / 2 * (θ - θ') : ℝ) : ℂ)) f u

end QD
