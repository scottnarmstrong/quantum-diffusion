module

public import QD.Defs.M5.Gaussian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Proposition 9.5 (Fresh diagonal noise): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.Multiaffine

/-- **Proposition 9.5**.

Clause map (paper clause; Lean form; difference and reason):

* "Conditionally on given information, let `x = (x₁, …, x_k)` consist of independent real Gaussians of arbitrary means and standard
  deviations at least `σ_g > 0`": for every deterministic means `m : Fin k → ℝ` and deviations `s` with `σ_g ≤ sᵢ`, the law
  `γ = ⊗ᵢ N(mᵢ, sᵢ²)` (`Measure.pi` of `gaussianReal`). "Conditionally on given information" and "coefficients fixed by this
  information": the information enters only through these parameters and the fixed `p`, `Ψ`; the statement holds for every value
  of them, which is the conditional statement for each value of the information (regular conditional law; `M5FreshClaim`).
* "Let `p ≢ 0` be a complex polynomial affine in each variable separately": `p : MvPolynomial (Fin k) ℂ`, `p ≠ 0`,
  `QD.IsMultiaffine p`.
* "For every `a ∈ (0,1)` and `v ≥ 0`, `E|p(x - iv𝟙)/p(x)|^a ≤ (1 + C_a(v/σ_g)^a)^k`" ((9.12)): `C_a` depends only on
  `a` (chosen after `a`, before `σ_g, k, p, v`, as the proof gives it: the density bound of one Gaussian). The ratio is taken in
  `[0, ∞]` (`‖·‖ₑ / ‖·‖ₑ`), so it is `∞`, not Lean's `0`, where `p(x) = 0` and the numerator is positive (where both vanish the
  `ENNReal` quotient `0/0` is `0`; either way only a null set); the expectation is a lower Lebesgue integral.
* "If `Y⁻¹ = diag(x) + Ψ`, with `Ψ` fixed by the same information and `Im Ψ ⪯ 0`, then `E ς(Y)^{1/2} ≤ (1 + Cσ_g^{-1/2})^k`"
  ((9.13)): `C` absolute (first quantifier); `Y = (diag(x) + Ψ)⁻¹`; the hypothesis `Y⁻¹ = …` presupposes invertibility,
  asserted as a conclusion: `diag(x) + Ψ` is invertible for almost every `x`.
* Added (proved in the proof at the proof of Proposition 9.5 and used by Proposition 9.1 at the proof of Lemma 9.8): (9.14): for
  every
  square `Y` with `Im Y ⪰ 0`, `ς(Y)² ≤ det(Id + Y^*Y) ≤ |det(Id - iY)|²` (the determinant of the positive matrix is real).

Satisfiable and not vacuous: `k = 1`, `p = X₀` (multiaffine), `Ψ = -i`; the Gaussian measures are probability measures.

Uses: Proposition 9.1 ((9.14), the multiaffine estimate in the telescoping), Lemma 13.11 (§13, (9.12) with a
small shift), Lemma 14.7 (§14, (9.13) on a small set of orbitals chosen before the last increments), with
`M5FreshClaim`.

Words of the paper's proof: expansion `p(x - iv𝟙) = ∑_𝒜 (-iv)^{|𝒜|}∂_𝒜 p(x)`; the slope `∂_j p` is a.e. nonzero; the one-variable
bound `E|x_j - w|^{-a} ≤ C_a σ_g^{-a}`; subadditivity of `t ↦ t^a`; for (9.13), `p = det(diag(x) + Ψ)`, `Im Y = -Y^*(Im Ψ)Y`,
`(Id - iY)^*(Id - iY) = Id + Y^*Y + 2 Im Y`, `v = 1`, `a = 1/2`. -/
def Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
  (∀ a : ℝ, 0 < a → a < 1 → ∃ Ca : ℝ, 0 < Ca ∧
    ∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
    ∀ p : MvPolynomial (Fin k) ℂ, p ≠ 0 → IsMultiaffine p → ∀ v : ℝ, 0 ≤ v →
      ∫⁻ x, (‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ) - Complex.I * (v : ℂ)) p‖ₑ /
          ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ₑ) ^ a
        ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
      ENNReal.ofReal ((1 + Ca * (v / σg) ^ a) ^ k)) ∧
  (∀ (σg : ℝ) (k : ℕ) (m s : Fin k → ℝ), 0 < σg → (∀ i, σg ≤ s i) →
    ∀ Ψ : Matrix (Fin k) (Fin k) ℂ, (-matImPart Ψ).PosSemidef →
      (∀ᵐ x ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))),
        IsUnit (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)) ∧
      ∫⁻ x, ENNReal.ofReal (varsigma (Matrix.diagonal (fun i => ((x i : ℝ) : ℂ)) + Ψ)⁻¹ ^ (1 / 2 : ℝ))
        ∂(Measure.pi fun i => gaussianReal (m i) (Real.toNNReal (s i ^ 2))) ≤
      ENNReal.ofReal ((1 + C * σg ^ (-(1 / 2 : ℝ))) ^ k)) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ), (matImPart Y).PosSemidef →
    varsigma Y ^ 2 ≤ (1 + Yᴴ * Y).det.re ∧ (1 + Yᴴ * Y).det.re ≤ ‖(1 - Complex.I • Y).det‖ ^ 2

end QD.Multiaffine
