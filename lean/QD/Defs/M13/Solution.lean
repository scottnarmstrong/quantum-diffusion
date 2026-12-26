module

public import QD.Defs.Observables.Laws
public import QD.Defs.M11.Response
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The pairs of spectral parameters and the continuum solution `Ψ_f` of §18

Paper: :
"For `E ∈ I` consider both orders and all sign choices of the pairs `z₁ = E₁ ± iη`, `z₂ = E₂ ± iη` with
`r²(|E₁ - E| + |E₂ - E|) ≤ J^{ν₁}`, `J^{-ν₁} ≤ r²η ≤ J^{ν₁}` (18.1). For opposite signs write `z₊` for the upper parameter,
`z₋` for the lower one and `Δ := (z₊ - z₋)/(2i)` in either order. For a smooth test `f` let `f_r(x) := f(x/r)` … Define `Ψ_f` for
opposite signs … by `Ψ_f := (r²Δ - ½∇·𝒟_{M,J}(E)∇)^{-1} f` (18.2) … For equal signs let `Ψ_f = 0`."
§18.4: "the denominator `r²Δ + ½ξ·𝒟_{M,J}ξ` has real part at least `J^{-ν₁} + c|ξ|²`"; §16.8, proof of Lemma 21.2: the
transform of the solution is `f̂(ξ)/(r²Δ + ½ξᵀ𝒟ξ)` ("the Fourier multiplier … is `(r²Δ + ½ξᵀ𝒟_{M,J}(E)ξ)^{-1}`").

* `IsRowPair r J ν₁ E z₁ z₂`: (18.1) with a common `|Im z₁| = |Im z₂| = η > 0`.
* `IsOppositePair z₁ z₂`, `upperParam`, `lowerParam`, `rowDelta z₁ z₂ = (z₊ - z₋)/(2i)` (in either order).
* The Fourier transform `f̂(ξ) = ∫ e^{-iξ·x} f(x) dx` on `ℝ³` is D1's `QD.fourierR3` (first at the proof of Proposition 16.2, same convention), applied
  to the real test `f` read as a complex function.
* `rowSolution D κ f u`: the value at `u` of `(κ - ½∇·D∇)^{-1} f`, defined by its Fourier multiplier `(κ + ½ξᵀDξ)^{-1}`:
  `(2π)^{-3} ∫ e^{iξ·u} f̂(ξ) / (κ + ½ξᵀDξ) dξ`. This is the inverse of the constant-coefficient operator `κ - ½∇·D∇` on
  `L²(ℝ³)` (a Fourier multiplier), the paper's `(…)^{-1} f`. The formula is generic in the matrix `D`; the paper takes
  `D = 𝒟_{M,J}(E)`, which is characterized (D1's `QD.IsDiffusionMatrixJ P sol E J D`, through `a_J` = `QD.IsCoeffMatrixJ` and
  `ρ_J = QD.massJ`), so statements quantify over `D` with that predicate. **Side conditions** for statements: `D` symmetric positive semidefinite and `Re κ > 0` (so the multiplier is bounded;
  for opposite signs `Re(r²Δ) = r²η > 0`), and `f` smooth with compact support (so the integrand is integrable; Lean's Bochner
  integral is `0` otherwise). The decaying-solution characterization (`(κ - ½∇·D∇)Ψ = f`, `Ψ → 0`) is a statement.
* `rowSolutionPair D r z₁ z₂ f u`: `Ψ_f` of (18.2) for the pair: `rowSolution D (r²Δ) f u` for opposite signs, `0` for
  equal signs.
-/

@[expose] public section

open MeasureTheory Complex

namespace QD

/-- The pairs of (18.1) (§18): `z₁ = E₁ ± iη`, `z₂ = E₂ ± iη` (any signs, either order) with `η > 0`,
`r²(|E₁ - E| + |E₂ - E|) ≤ J^{ν₁}` and `J^{-ν₁} ≤ r²η ≤ J^{ν₁}`. -/
def IsRowPair (r J ν₁ E : ℝ) (z₁ z₂ : ℂ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ |z₁.im| = η ∧ |z₂.im| = η ∧ r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ J ^ ν₁ ∧
    J ^ (-ν₁) ≤ r ^ 2 * η ∧ r ^ 2 * η ≤ J ^ ν₁

/-- Two spectral parameters of opposite signs (one in each open half-plane). -/
def IsOppositePair (z₁ z₂ : ℂ) : Prop :=
  z₁.im * z₂.im < 0

/-- The upper parameter `z₊` of a pair of opposite signs (§18). -/
noncomputable def upperParam (z₁ z₂ : ℂ) : ℂ :=
  if 0 < z₁.im then z₁ else z₂

/-- The lower parameter `z₋` of a pair of opposite signs (§18). -/
noncomputable def lowerParam (z₁ z₂ : ℂ) : ℂ :=
  if 0 < z₁.im then z₂ else z₁

/-- `Δ = (z₊ - z₋)/(2i)` for a pair of opposite signs, in either order (§18). -/
noncomputable def rowDelta (z₁ z₂ : ℂ) : ℂ :=
  (upperParam z₁ z₂ - lowerParam z₁ z₂) / (2 * I)

/-- The quadratic form `ξᵀ D ξ` of a real `3 × 3` matrix at `ξ ∈ ℝ³`. -/
def quadForm (D : Matrix (Fin 3) (Fin 3) ℝ) (ξ : R3) : ℝ :=
  dotProduct (WithLp.ofLp ξ) (D.mulVec (WithLp.ofLp ξ))

/-- **The continuum solution** `((κ - ½∇·D∇)^{-1} f)(u)` ((18.2), §18), by its Fourier multiplier
`(κ + ½ξᵀDξ)^{-1}` (§18.4): `(2π)^{-3} ∫ e^{iξ·u} f̂(ξ)/(κ + ½ξᵀDξ) dξ`, with `f̂ = QD.fourierR3 f` (proof of Proposition
16.2). -/
noncomputable def rowSolution (D : Matrix (Fin 3) (Fin 3) ℝ) (κ : ℂ) (f : R3 → ℝ) (u : R3) : ℂ :=
  ((2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    ∫ ξ, cexp (I * (inner ℝ ξ u : ℂ)) * fourierR3 (fun x => (f x : ℂ)) ξ / (κ + (quadForm D ξ / 2 : ℝ))

/-- `Ψ_f` of (18.2) for a pair `(z₁, z₂)` (§18): `(r²Δ - ½∇·D∇)^{-1} f` for opposite signs, `0` for equal signs;
the paper's `D` is `𝒟_{M,J}(E)` (`QD.IsDiffusionMatrixJ`). -/
noncomputable def rowSolutionPair (D : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (z₁ z₂ : ℂ) (f : R3 → ℝ) (u : R3) : ℂ :=
  open Classical in
  if IsOppositePair z₁ z₂ then rowSolution D ((r : ℂ) ^ 2 * rowDelta z₁ z₂) f u else 0

end QD
