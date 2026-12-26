module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Text claim `M5GaussianClaim` ((9.19): moments of `ς` of Gaussian blocks): the exact statement

Source: §9.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5GaussianClaim

/-- **Text claim `M5GaussianClaim`** ((9.19)), §9.5.

Setting of §9: a finite graph `G` of sites `σ` with degree at most `Δ`, `M` orbitals, `H'` with law `μ`
(`QD.M5.IsBlockGaussianLaw G c_g C_g M μ`, `0 < c_g ≤ C_g`), a set `Ω` of sites, `k_Ω = M|Ω|`; `∂⁺Ω = QD.outerBoundary G Ω`,
`𝒲 = H'_{∂⁺Ω,Ω}` (§9.2). "We take `M` sufficiently large": `∃ M₀` (not needed by the proof; kept for uniformity with the section).

Clause map (paper clause; Lean form; difference and reason):

* "For `Z = H'_{ΩΩ}` or `Z = 𝒲`, and for a fixed `a > 0`, `E ς(Z)^a ≤ e^{C_a k_Ω}`": `Z = compress H' (orbitalsOf M Ω)` and
  `Z = rectBlock H' (orbitalsOf M ∂⁺Ω) (orbitalsOf M Ω)`; `C_a` depends on `a` and the section's constants (chosen after `a`); lower
  Lebesgue integrals over `μ`.

Satisfiable and not vacuous: the law exists; `Ω = ∅` gives `ς = 1 ≤ 1`.

Uses: Lemma 9.8 (one site), Proposition 9.1 (the Schur formula), Proposition 9.9.

Words of the paper: `Tr(Z^*Z) ≤ (C/M)` times at most `Ck_ΩM` independent standard Gaussian squares (degree bound);
`ς(Z)^a ≤ b^{ak_Ω} exp(a Tr(Z^*Z)/(2b²))`; `Ca/b² ≤ 1/2`; the Gaussian integral. -/
def Stmt : Prop :=
  ∀ cg Cg : ℝ, 0 < cg → cg ≤ Cg → ∀ Δ : ℕ, ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, 0 < Ca ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj], (∀ x, G.degree x ≤ Δ) →
  ∀ μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ), M5.IsBlockGaussianLaw G cg Cg M μ → ∀ Ω : Finset σ,
    ∫⁻ H, ENNReal.ofReal (varsigma (compress H (orbitalsOf M Ω)) ^ a) ∂μ ≤
        ENNReal.ofReal (Real.exp (Ca * (M * Ω.card))) ∧
    ∫⁻ H, ENNReal.ofReal (varsigma (rectBlock H (orbitalsOf M (outerBoundary G Ω)) (orbitalsOf M Ω)) ^ a) ∂μ ≤
        ENNReal.ofReal (Real.exp (Ca * (M * Ω.card)))

end QD.M5GaussianClaim
