module

public import QD.Defs.M5.Gaussian
public import QD.Defs.M5.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Lemma 9.7 (Linear combinations of minors): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace QD.M5Polynomial

/-- **Lemma 9.7**.

Setting of §9: a finite graph `G` of sites `σ` with degree at most `Δ`, `M` orbitals, `H'` with the Gaussian law
`μ` (`QD.M5.IsBlockGaussianLaw G c_g C_g M μ`, `0 < c_g ≤ C_g`), a set `Ω` of sites, its orbitals `𝓘 = QD.orbitalsOf M Ω`,
`k_Ω = M|Ω|`. "We take `M` sufficiently large": `∃ M₀`. Constants depend on `c_g, C_g, Δ` and `C₀` (the bound `|z| ≤ C_z` is not
needed here: the spectral parameter enters only through the frozen exterior part below).

Clause map (paper clause; Lean form; difference and reason):

* "Let `p` be a linear combination of minors of order `k` of `𝒦`, with coefficients determined by `𝓕_Ω`": by the Schur formula
  (`M5ImaginaryClaim`) `𝒦 = H'_{ΩΩ} + F` with `F = -z - 𝒲^*𝒴^{(Ω)}𝒲` determined by `𝓕_Ω`, and `H'_{ΩΩ}` independent of `𝓕_Ω`. So
  `E_Ω` is the integral over the law of `H'` with the `𝓕_Ω`-data frozen: for every fixed `F` and fixed coefficients `wₜ`,
  `p(H') = P(H'_{𝓘𝓘} + F)` where `P = ∑ₜ wₜ det(X_{rₜ,cₜ})` is a polynomial in the formal entries `X_{ab}` (`MvPolynomial (𝓘 × 𝓘) ℂ`),
  each `det(X_{rₜ,cₜ})` a minor of order `k` (rows `rₜ`, columns `cₜ`, injections `Fin k ↪ 𝓘`). The statement holds for every `F`
  (the proof does not use the form of `F`), which is the conditional statement for each value of `𝓕_Ω`.
* "Suppose that, after collecting identical minors, one minor admitting an allowed bijection has coefficient of modulus at least
  `e^{-C₀k_Ω}`": there are a column set `𝓙`, a row set `𝓘'` and an allowed bijection `β : 𝓙 ≃ 𝓘'` (`QD.IsAllowedBijection`) such
  that the coefficient of the monomial `∏_{j ∈ 𝓙} X_{β(j), j}` in `P` has modulus at least `e^{-C₀ k_Ω}`. This is exactly the
  collected coefficient of the minor `(𝓘', 𝓙)` up to sign: the monomial occurs in that minor with coefficient `±1` and in no other
  minor of order `k` (a degree-`k` monomial determines the rows and the columns), as the proof says (proof of Lemma 9.7).
* "Then `‖p‖_{L²_Ω} ≥ e^{-Ck_Ω}`, `E_Ω|p|^{-1/4} ≤ e^{Ck_Ω}`" ((9.16)), `C` depending also on `C₀`: lower Lebesgue
  integrals over `μ`; `|p|^{-1/4}` in `[0, ∞]` (`∞` where `p = 0`).

Satisfiable and not vacuous: `k = 0` (the empty determinant one, "the argument includes `k = 0`") with `N = 1`, `w = 1`:
`P = 1`, the coefficient of the empty monomial is `1`.

Uses: Proposition 9.1 (proof of Lemma 9.8), Proposition 9.9, Lemma 9.8 (one site), Lemma 19.6 (§19). Each
conditions on `𝓕_Ω` and applies this at the frozen value of `F`.

Words of the paper's proof: grouping of each real diagonal variable with its row above the diagonal (`k_Ω` groups, degree at most
two per group); Lemma 9.6 with `a = 1/4`; the degree-`k` homogeneous part; `∏ₓ kₓ! ≥ M^k e^{-2k_Ω}` permuted monomials
((9.17)); the norm `∑ ι!|u_ι|²` and the unitary substitution to real variables; Hermite polynomials. -/
def Stmt : Prop :=
  ∀ cg Cg C₀ : ℝ, 0 < cg → cg ≤ Cg → 0 ≤ C₀ → ∀ Δ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) [DecidableRel G.Adj], (∀ x, G.degree x ≤ Δ) →
  ∀ μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ), M5.IsBlockGaussianLaw G cg Cg M μ →
  ∀ Ω : Finset σ,
    ∀ (k N : ℕ) (r c : Fin N → (Fin k ↪ orbitalsOf M Ω)) (w : Fin N → ℂ),
    let P : MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ :=
      ∑ t, MvPolynomial.C (w t) *
        ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (orbitalsOf M Ω × orbitalsOf M Ω) ℂ)).submatrix
          (r t) (c t)).det
    (∃ (I J : Finset (orbitalsOf M Ω)) (β : J ≃ I), IsAllowedBijection G (fun a : orbitalsOf M Ω => a.1.1) β ∧
      Real.exp (-(C₀ * (M * Ω.card))) ≤
        ‖P.coeff (∑ j : J, Finsupp.single ((β j : orbitalsOf M Ω), (j : orbitalsOf M Ω)) 1)‖) →
    ∀ F : Matrix (orbitalsOf M Ω) (orbitalsOf M Ω) ℂ,
      ENNReal.ofReal (Real.exp (-(C * (M * Ω.card)))) ≤
        (∫⁻ H, ‖MvPolynomial.eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ∧
      ∫⁻ H, ‖MvPolynomial.eval (fun ab => (compress H (orbitalsOf M Ω) + F) ab.1 ab.2) P‖ₑ ^ (-(1 / 4 : ℝ)) ∂μ ≤
        ENNReal.ofReal (Real.exp (C * (M * Ω.card)))

end QD.M5Polynomial
