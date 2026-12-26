module

public import QD.Defs.M9.Parameters
public import QD.Defs.M12.Coefficients

/-!
# Claim `M12rangeClaim` (§17.2, the range (17.13) of the coefficients): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QD.M12rangeClaim

/-- **Claim `M12rangeClaim`**, §17.2 ("Let `v_0 := min_{E∈I} v_*(E) > 0`. For every sufficiently large
`M`, the pair `(ρ_J, a_J)` belongs to the compact convex set of pairs `(ρ, a)` with (17.13) `½ ≤ ρ ≤ 2`, `a = aᵗ`,
`(c_*/4)Id ⪯ a ⪯ ½Id`. Taking `CM^{-0.38} ≤ c_*/2` in (16.4) gives …").

Clause map (paper clause; Lean form; difference and reason):

* Setting of §17: `IsAdmissibleLaw μ c_* R_dep`, `I = [lo,hi] ⊂ (-2,2)`, `E ∈ I`, `J = J_j`; the pair `(ρ_J, a_J)` is
  `QD.massJ` and every `A` with `QD.IsCoeffMatrixJ` for the law `P = QD.inputLaw μ` and every upper solution choice `sol` (the
  named pair of Proposition 16.1). The Theorem 3.3 prefix restricted to the L1 block (`p.B`), before the law
  (only `B` occurs).
* "`v_0 := min_{E∈I} v_*(E) > 0`": `∃ v₀ > 0` with `v₀ ≤ v_*(E) ≤ 1` on `I` (the users take `v_* ∈ [v_0, 1]`, §17.3, Lemma 17.4).
* "For every sufficiently large `M`, the pair belongs to (17.13)": `∃ M₀, ∀ M ≥ M₀`, `QD.InCoeffRange c_* ρ_J a_J`.

Satisfiable: admissible laws exist.

Uses: Lemma 17.4 (pairs in the range), Proposition 17.1, Proposition 17.2, Proposition 3.6 (the range is compact and convex).

Words of the paper's justification: (16.4) with `CM^{-0.38} ≤ c_*/2`; `6c_* ≤ ½`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  (∃ v₀ : ℝ, 0 < v₀ ∧ ∀ E ∈ Set.Icc lo hi, v₀ ≤ vStarReal E ∧ vStarReal E ≤ 1) ∧
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∀ (μ : Measure Cond) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc lo hi, ∀ j : ℕ,
    let J := lengthJ M B j
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E J A → InCoeffRange cstar (massJ (inputLaw μ) sol E J) A

end QD.M12rangeClaim
