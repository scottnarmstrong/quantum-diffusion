module

public import QD.Defs.M5.Gaussian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lemma 9.8 (An imaginary shift on one site): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M5Block

/-- **Lemma 9.8**.

Setting of §9: a finite graph `G` of sites `σ`, `M` orbitals, `H'` with law `μ` (`QD.M5.IsBlockGaussianLaw G c_g C_g M μ`,
`0 < c_g ≤ C_g`). `H'_{xx}` is the diagonal block at the site `x`, `compress H' (QD.orbitalsOf M {x})`. "We take `M` sufficiently large":
`∃ M₀`; `C` depends on `c_g, C_g` only (one site: the degree bound and `C_z` play no role, and are not assumed).

Clause map (paper clause; Lean form; difference and reason):

* "For every site `x` and all fixed Hermitian `M × M` matrices `Ψ, Φ` with `Φ ⪰ 0`": `Ψ, Φ` on the orbitals of `x`,
  `Ψ.IsHermitian`, `Φ.PosSemidef` (Hermitian included).
* "`E|det(Ψ + H'_{xx} - iΦ - i Id)/det(Ψ + H'_{xx} - iΦ)|^{1/8} ≤ e^{CM}`" ((9.20)): the quotient in `[0, ∞]` (`‖·‖ₑ / ‖·‖ₑ`,
  `∞` where the denominator vanishes, a null set by the proof's last line), lower Lebesgue integral over `μ`.

Satisfiable and not vacuous: the law exists (`QD.gaussMatLaw`), `Ψ = Φ = 0`.

Uses: Proposition 9.1 (proof of Lemma 9.8, the telescoping (9.23), with `Ψ` and `Φ` frozen by the conditioning on all entries but
the diagonal block at `x_j`: the conditional law of the block is the law of `H'_{xx}`, so the lemma applies to each value of the
conditioning information).

Words of the paper's proof: Step 1 (9.21) (`L²` norms of `det(Ψ + H'_{xx} - iv)` compared to `ς(Ψ)`; a `1/4`-net; Schur
determinant with a fresh block; `q!(c_g/M)^q ≥ e^{-CM}`); Step 2 (9.22) (Cauchy–Schwarz and Lemma 9.6), the function
`𝓛_ε(w)` holomorphic in the closed upper half-plane, subharmonicity of `|𝓛_ε|^{1/8}` on the disk, Fatou. -/
def Stmt : Prop :=
  ∀ cg Cg : ℝ, 0 < cg → cg ≤ Cg → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)),
    M5.IsBlockGaussianLaw G cg Cg M μ → ∀ (x : σ) (Ψ Φ : Matrix (orbitalsOf M {x}) (orbitalsOf M {x}) ℂ),
    Ψ.IsHermitian → Φ.PosSemidef →
      ∫⁻ H, (‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ - Complex.I • (1 : Matrix _ _ ℂ)).det‖ₑ /
          ‖(Ψ + compress H (orbitalsOf M {x}) - Complex.I • Φ).det‖ₑ) ^ (1 / 8 : ℝ) ∂μ ≤
        ENNReal.ofReal (Real.exp (C * M))

end QD.M5Block
