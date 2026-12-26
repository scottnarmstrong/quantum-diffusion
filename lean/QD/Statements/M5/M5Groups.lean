module

public import QD.Defs.M5.Gaussian

/-!
# Lemma 9.6 (inverse moments of polynomials of groups of Gaussians): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QD.M5Groups

/-- **Lemma 9.6**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `p` be a nonzero complex polynomial of `q` independent groups of independent standard real Gaussians, of total degree at
  most two in each group": variables indexed by a finite type `κ`, law `QD.stdGaussianVec κ` (independent standard real
  Gaussians), groups given by `grp : κ → Fin q`; `p : MvPolynomial κ ℂ`, `p ≠ 0`, `QD.HasGroupDegreeAtMost p grp 2`.
* "For every `0 < a < 2/5`, `E|p|^{-a} ≤ C_a^q ‖p‖_{L²}^{-a}`": `C_a` depends only on `a` (before `q`, `κ`, `p`: "one factor
  `C_a` per group", the constant of one group); `|p|^{-a}` in `[0, ∞]` (`∞` on the null set `p = 0`, not Lean's junk `0`);
  `‖p‖_{L²} = QD.gaussPolyNorm p`.
* "`log ‖p‖_{L²} - C_a q ≤ E log|p| ≤ log ‖p‖_{L²}`": `E log|p|` is a Bochner integral, so its integrability is asserted (the
  paper's two-sided bound implies it); `‖p‖_{L²}` is asserted finite and positive so that its logarithm is the paper's (a
  polynomial of Gaussians is in `L²`, and `p ≠ 0`).

Satisfiable and not vacuous: `q = 1`, `κ` one variable, `p = X` (degree one); `‖X‖_{L²} = 1` (example `‖1‖_{L²} = 1`).

Uses: Lemma 9.7 (`a = 1/4`), Lemma 9.8 ((9.22)), Proposition 9.1 (the
logarithmic bounds).

Words of the paper's proof: Carbery–Wright for the real or imaginary part of larger norm (background
`QD.Background.CarberyWright`); orthonormal expansion in the first group; convexity of `u ↦ u^{-a/2}`; induction on the groups;
Jensen for `|p|^{-a}` and `|p|²`. -/
def Stmt : Prop :=
  ∀ a : ℝ, 0 < a → a < 2 / 5 → ∃ Ca : ℝ, 0 < Ca ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (q : ℕ) (grp : κ → Fin q) (p : MvPolynomial κ ℂ), p ≠ 0 →
      HasGroupDegreeAtMost p grp 2 →
      0 < gaussPolyNorm p ∧ gaussPolyNorm p < ⊤ ∧
      ∫⁻ x, ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ₑ ^ (-a) ∂stdGaussianVec κ ≤
        ENNReal.ofReal (Ca ^ q) * gaussPolyNorm p ^ (-a) ∧
      Integrable (fun x => Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖) (stdGaussianVec κ) ∧
      Real.log (gaussPolyNorm p).toReal - Ca * q ≤
        ∫ x, Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ∂stdGaussianVec κ ∧
      ∫ x, Real.log ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ∂stdGaussianVec κ ≤ Real.log (gaussPolyNorm p).toReal

end QD.M5Groups
