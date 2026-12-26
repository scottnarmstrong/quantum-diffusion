module

public import QD.Defs.M11.Fields

/-!
# Claim `ExistPhiRPoly` (`Φ_R` and `Υ_R` are polynomials): the exact statement
-/

@[expose] public section

open Polynomial

namespace QD.ExistPhiRPoly

/-- **Claim `ExistPhiRPoly`**, §16.6: "For integers `R ≥ 2` and `0 ≤ λ ≤ 12` let
`Φ_R(λ) := (sin(R arcsin √(λ/12))/(R√(λ/12)))⁴`, `Υ_R(λ) := (1 - Φ_R(λ))/λ`, with the values at zero given by continuity. By the
sine addition formula the quotient before taking the fourth power is a polynomial of degree `R-1` and definite parity in
`√(1-λ/12)`. Its fourth power is a polynomial of degree at most `2R` in `λ`, with value one at zero. Thus both functions in
(16.23) are polynomials."

Clause map (paper clause; Lean form; difference and reason):
* "For integers `R ≥ 2` and `0 ≤ λ ≤ 12`": `∀ R : ℕ, 2 ≤ R`, `∀ t ∈ [0, 12]`.
* `Φ_R`, `Υ_R` "with the values at zero given by continuity": the formulas `QD.phiR`, `QD.upsilonR` (values `1` and `(R²-1)/18` at
  zero).
* "both functions … are polynomials": they agree on `[0, 12]` with the polynomials `QD.phiRPoly R` (`R⁻⁴ P(1 - λ/12)`,
  `P = contract 2 (U_{R-1}⁴)`) and `QD.upsilonRPoly R = (1 - Φ_R)/X` that define `Φ_R(𝓛)`, `Υ_R(𝓛)` and `𝒫_R` (`QD.phiROp`,
  `QD.upsilonROp`, `QD.projR`). This is what makes those operators the paper's.
* "of degree at most `2R` in `λ`, with value one at zero": `natDegree (phiRPoly R) ≤ 2R` and `(phiRPoly R).eval 0 = 1`.

Not vacuous: no hypothesis beyond `R ≥ 2`.

Uses: Lemma 16.8 (`Φ_R(𝓛)`, `𝒫_R` through `QD.phiROp`, `QD.projR`; its proof reads the symbol
`Φ_R(2∑(1 - cos ξᵢ))` and the bounds `0 ≤ Φ_R ≤ min{1, CR^{-4}λ^{-2}}`, `0 ≤ 1 - Φ_R ≤ C min{1, R²λ}` of §16.6 on the
formula), and through it Lemma 16.9 (`Y_0 = Φ_R(𝓛)(ϖ_J - ρ_J)`, the potentials `Υ_R(𝓛)∂*`).

Words of the justification: `sin(Rθ)/(R sin θ) = U_{R-1}(cos θ)/R` with `sin θ = √(λ/12)`, `θ ∈ [0, π/2]`; `U_{R-1}⁴` is even. -/
def Stmt : Prop :=
  ∀ R : ℕ, 2 ≤ R →
    (∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t ∧ (upsilonRPoly R).eval t = upsilonR R t) ∧
    (phiRPoly R).natDegree ≤ 2 * R ∧ (phiRPoly R).eval 0 = 1

end QD.ExistPhiRPoly
