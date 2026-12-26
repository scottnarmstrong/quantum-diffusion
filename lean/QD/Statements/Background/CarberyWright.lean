module

public import QD.Defs.M5.Gaussian
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The Carbery–Wright inequality for polynomials of degree at most two in standard Gaussians
-/

@[expose] public section

open MeasureTheory

namespace QD.CarberyWright

/-- **Carbery–Wright, degree `≤ 2`, Gaussian: `P[|p| ≤ ε ‖p‖_{L²}] ≤ C ε^{1/2}` with an absolute constant `C`.**

Source: A. Carbery and J. Wright, *Distributional and `L^q` norm inequalities for polynomials over convex bodies in `ℝⁿ`*, Math.
Res. Lett. 8 (2001), Theorem 8 (for a log-concave probability measure on `ℝⁿ` and a polynomial `p` of degree at most `d`,
`(∫|p|^{q/d})^{1/q} μ{|p| ≤ α} ≤ C q α^{1/d}`, `C` absolute); with `q = 2d` and `α = ε ‖p‖_{L²}` this gives the Gaussian form
`P[|p(ξ)| ≤ ε (𝔼 p(ξ)²)^{1/2}] ≤ C d ε^{1/d}` for a standard Gaussian vector `ξ` of any dimension. Here `d = 2`.

The paper's sentence (proof of Lemma 9.6, Step 1 of Lemma 9.6): "Let `p_r` be the real or imaginary part of `p`
of larger `L²` norm … It has degree at most two and the Gaussian measure is log-concave, so the Carbery–Wright inequality
[Theorem 8] gives `P[|p_r| ≤ ε‖p_r‖_{L²}] ≤ C ε^{1/2}` for `ε > 0`, with an absolute constant `C`."

Clause map (source clause; Lean form; difference and reason):
* "an absolute constant `C`": `∃ C : ℝ, ∀ κ p ε, …` (independent of the number of variables and of `p`).
* "the Gaussian measure" (one group of independent standard real Gaussians, Lemma 9.6): `stdGaussianVec κ` on
  `κ → ℝ`, `κ` any finite type (`Type`, universe `0`). Carbery–Wright hold for every log-concave measure; only the standard
  Gaussian is used, so only it is stated.
* "`p_r`, real, of degree at most two": `p : MvPolynomial κ ℝ` with `p.totalDegree ≤ 2`, evaluated by `MvPolynomial.eval x p`.
* "`p` nonzero" (the hypothesis of Lemma 9.6; without it the event is everything): `p ≠ 0`. A nonzero polynomial has
  `‖p‖_{L²} > 0`, so the hypothesis is not weaker than `‖p_r‖_{L²} > 0`, which is what the paper has.
* "`‖p_r‖_{L²}`": `(∫⁻ |p|²)^{1/2}` in `[0, ∞]` (the same lower-integral form as `QD.gaussPolyNorm`); it is finite for
  polynomials (Gaussian moments), so the event is not `univ` for a junk reason.
* "`P[|p_r| ≤ ε‖p_r‖_{L²}] ≤ C ε^{1/2}` for `ε > 0`": `γ {x | ‖p(x)‖ₑ ≤ ofReal ε * ‖p‖_{L²}} ≤ ofReal (C ε^{1/2})`, `0 < ε`.
  Note that `ε^{2/5}` would suffice for Lemma 9.6 (it integrates against `a ε^{-1-a} dε`, `a < 2/5`); the
  paper's (true, cited) exponent `1/2` is kept.

Uses: proof of Lemma 9.6 (Step 1 of Lemma 9.6), the only citation; through Lemma 9.6 (applied with
`a = ¼` in Lemma 9.7) it reaches Proposition 9.9, Proposition 13.3 and §§8, 9, 14.

Satisfiable hypotheses: `p = X i` (example below). Not vacuous: for `p = X i` and small `ε` the set is a slab of Gaussian
measure about `ε √(2/π)`. -/
def Stmt : Prop :=
  ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] (p : MvPolynomial κ ℝ), p.totalDegree ≤ 2 → p ≠ 0 →
    ∀ ε : ℝ, 0 < ε →
      stdGaussianVec κ {x : κ → ℝ | ‖MvPolynomial.eval x p‖ₑ ≤
          ENNReal.ofReal ε * (∫⁻ y, ‖MvPolynomial.eval y p‖ₑ ^ (2 : ℝ) ∂stdGaussianVec κ) ^ (1 / 2 : ℝ)} ≤
        ENNReal.ofReal (C * ε ^ (1 / 2 : ℝ))

/-- The hypotheses are satisfiable: a coordinate is a nonzero polynomial of degree one. -/
example : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 ∧ (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ≠ 0 := by
  refine ⟨?_, MvPolynomial.X_ne_zero 0⟩
  rw [MvPolynomial.totalDegree_X]
  norm_num

end QD.CarberyWright
