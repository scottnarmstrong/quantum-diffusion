module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Coefficients

/-!
# Claim `ExistStatEnergy` (`B_J` acts on square-integrable stationary fields): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.ExistStatEnergy

/-- **Claim `ExistStatEnergy`**, §16.3 ("By Lemma 16.6 and the sum in
(16.15), this gives a bounded self-adjoint operator, first on finitely supported fields and then on `ℓ²`") and
the proof of Proposition 16.1 (proof of Proposition 16.1: "the bounds pass to the stationary space"; "Conditional expectation
given
these inputs … also commutes with `B_J`, by the finite row formula"), which give the minimum (16.3) of §16.1 its
meaning: `B_J` maps square-integrable stationary fields to square-integrable stationary fields, so the energy
`⟨(ξ+u, w), B_J(ξ+u, w)⟩_st` is the integral of an integrable function.

Clause map (paper clause; Lean form; difference and reason):
* Setting and constants exactly as in `QD.PHomog.Stmt` (the setting of §16 ): `c_* ∈ (0, 1/12]`, a bulk interval
  `[a, b] ⊂ (-2, 2)`, the Theorem 3.3 prefix restricted to the L1 block, then `∀ R_dep, ∃ M₀` ("We allow the
  threshold on `M` to depend also on `R_dep`" ), `∀ μ` admissible, `∀ M ≥ M₀`, `E ∈ QD.intervalSym [a, b]`, `J = J_j`,
  `P = QD.inputLaw μ`, every choice `sol` of upper solutions at `(s_J, E + iJ^{-10})`.
* "a bounded … operator … on the stationary space": for every stationary field `F` (a function of the inputs with values in
  `ℝ³ × ℝ`, `Option (Fin 3)` indexing the edge and scalar components) whose components are in `L²(P)`, the components of
  `B_J F = QD.statApply sol E J F` are in `L²(P)` (measurability included).
* the energy of (16.3) is the integral of an integrable function: `ω ↦ ∑_k F_k(ω) (B_J F)_k(ω)` is `P`-integrable, so
  `QD.stEnergy P sol E J F` is not a junk integral and `QD.coeffQuadJ` is the infimum the paper means.
* Not restated: the integrability of `ϖ_J(0)` (so that `ρ_J = QD.massJ` is not a junk integral), which is a clause of
  `QD.PHomog.Stmt`; the range `J^{101}` of the rows, a clause of `QD.EllipticClaim.Stmt`.

Not vacuous: admissible laws exist (constant field `1/12`, `R_dep = 1`); `F = 0` and the constant fields satisfy the hypothesis.

Uses: Proposition 16.1 (§16.1) and every statement that reads `a_J` through `QD.IsCoeffMatrixJ` / `QD.coeffQuadJ` or the
minimizers `QD.IsCoeffMinimizer` (Proposition 3.5, Proposition 3.6, Proposition 17.2, Proposition 17.1, Lemma 16.9,
Lemma 16.10, Proposition 16.3, `RowsContinuumClaim`, `DMIdentifyClaim`).

Words of the justification: (16.18) on every (C3) sample (`EllipticClaim`): rows of range `J^{101}` with entries bounded by
`2`; stationarity of `P` under the input shifts (Lemma 16.4); (C3) holds `P`-almost surely, and on (C3) samples the upper
solutions are unique (Proposition 5.1) and depend continuously on finitely many inputs. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∀ Rdep : ℕ, ∃ M₀ : ℕ, ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep →
  ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ intervalSym (Set.Icc a b), ∀ j : ℕ,
    let J := lengthJ M B j
    let P : Measure (Input M) := inputLaw μ
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    ∀ F : Input M → Option (Fin 3) → ℝ, (∀ k, MemLp (fun ω => F ω k) 2 P) →
      (∀ k, MemLp (fun ω => statApply sol E J F ω k) 2 P) ∧
      Integrable (fun ω => ∑ k, F ω k * statApply sol E J F ω k) P

end QD.ExistStatEnergy
