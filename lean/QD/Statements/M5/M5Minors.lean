module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Proposition 9.1 (Gaussian minors): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Minors

/-- **Proposition 9.1** (proof Lemma 9.8, §9.5).

Setting of §9: `C_z < ∞`, `z` with `Im z > 0`, `|z| ≤ C_z`; a finite graph `G` of sites `σ` with degree at most `Δ`, `M`
orbitals per site, `H'` with law `μ` (`QD.M5.IsBlockGaussianLaw G c_g C_g M μ`, `0 < c_g ≤ C_g`); "the constants depend only on the
variance bounds, the degree bound and `C_z`" and "we take `M` sufficiently large": `∀ c_g C_g Δ C_z, ∃ C M₀, ∀ M ≥ M₀`. For a set `Ω`
of sites, `𝓘 = QD.orbitalsOf M Ω`, `k_Ω = M|Ω|`, `Y = QD.compressedResolvent H' z 𝓘`, `𝒦 = QD.compressionInverse H' z 𝓘`.
"Prescribed" data (`Ω`, `z`, `𝓘`, `𝓘'`) are fixed before sampling: they are universally quantified before `μ`-integration.

Clause map (paper clause; Lean form; difference and reason):

* "For every prescribed set `Ω` of sites on the graph, `E[ς(Y)^{1/8} + ς(𝒦)^{1/8}] ≤ 2exp(Ck_Ω)`" ((9.2)): lower Lebesgue
  integral over `μ` (the integrand is finite pointwise; `𝒦 = Y⁻¹` is a genuine inverse for Hermitian `H'`, `M5ImaginaryClaim`, and the
  law is supported on Hermitian matrices).
* "Let `1 ≤ k ≤ k_Ω`. If every two sets of `k` orbitals in `Ω` are joined by `k` vertex-disjoint paths in its orbital graph":
  `∀ I J`, `|I| = |J| = k → QD.HasDisjointPaths (QD.orbitalGraph G Ω M) I J`.
* "then for every two prescribed such sets `𝓘, 𝓘'`, `E[(det(Im Y)_{𝓘'𝓘'}/det(Im Y)_{𝓘𝓘})^{1/64}] ≤ exp(Ck_Ω)`" ((9.3)): the
  principal minors `QD.principalMinor (Im Y) 𝓘` are real (Hermitian matrix); the quotient of their real parts is taken in `[0, ∞]`
  (`ENNReal.ofReal a / ENNReal.ofReal b`, `∞` if `b = 0`, never Lean's junk `0`). Added (rule 3): the denominator is positive
  `μ`-almost surely (`Im Y ≻ 0`), so the quotient is the paper's.

Satisfiable and not vacuous: the law exists (`QD.gaussMatLaw`); for `Ω` one site and `k = 1` the hypothesis holds (orbitals at one site
form a clique).

Uses: Lemma 9.10 (443: (9.2) with Markov at level `e^{Mb}` and (9.3) for all pairs of order
`⌊5M/2⌋`), Proposition 9.9 ((9.2) before conditioning), Proposition 13.3 (§13), Lemma 19.6 (§19), and itself
(the bound for `Y` on the exterior graph with the set `∂⁺Ω`, proof of Lemma 9.8: same form, another graph).

Words of the paper's proof: (9.14) (`ς(Y) ≤ |det(𝒦 - i)/det 𝒦|`); telescoping over sites (9.23) with Lemma 9.8 and
Jensen; Lemma 9.6 logarithmic bounds, (9.22); for `𝒦` the Schur formula, (9.18), independence, (9.19). For
the ratio: Jacobi's complementary minor identity, Cauchy–Binet, (9.24), Lemma 9.7 conditionally, Cauchy–Schwarz. -/
def Stmt : Prop :=
  ∀ cg Cg Cz : ℝ, 0 < cg → cg ≤ Cg → ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj], (∀ x, G.degree x ≤ Δ) →
  ∀ μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ), M5.IsBlockGaussianLaw G cg Cg M μ →
  ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ Cz → ∀ Ω : Finset σ,
    ∫⁻ H, ENNReal.ofReal (varsigma (compressedResolvent H z (orbitalsOf M Ω)) ^ (1 / 8 : ℝ) +
        varsigma (compressionInverse H z (orbitalsOf M Ω)) ^ (1 / 8 : ℝ)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp (C * (M * Ω.card))) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ M * Ω.card →
      (∀ I J : Finset (orbitalsOf M Ω), I.card = k → J.card = k → HasDisjointPaths (orbitalGraph G Ω M) I J) →
      ∀ I I' : Finset (orbitalsOf M Ω), I.card = k → I'.card = k →
        (∀ᵐ H ∂μ, 0 < (principalMinor (matImPart (compressedResolvent H z (orbitalsOf M Ω))) I).re) ∧
        ∫⁻ H, (ENNReal.ofReal (principalMinor (matImPart (compressedResolvent H z (orbitalsOf M Ω))) I').re /
            ENNReal.ofReal (principalMinor (matImPart (compressedResolvent H z (orbitalsOf M Ω))) I).re) ^ (1 / 64 : ℝ) ∂μ ≤
          ENNReal.ofReal (Real.exp (C * (M * Ω.card)))

end QD.M5Minors
