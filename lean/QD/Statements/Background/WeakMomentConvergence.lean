module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weak convergence with a bounded higher moment gives convergence of integrals of continuous functions of lower growth
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace QD.WeakMomentConvergence

/-- **Uniform integrability under weak convergence.** If probability measures `μ_a` converge weakly to `ν` along a filter `l`,
and their `q`-th moments are eventually bounded by `C`, then for every continuous `f` with `|f(x)| ≤ K(1 + ‖x‖^p)`, `0 ≤ p < q`,
`f` is `ν`-integrable and `∫ f dμ_a → ∫ f dν`.

Source: Billingsley, *Convergence of Probability Measures* (2nd ed.), Thm. 3.5 and (3.18) (uniform integrability from a bounded
higher moment); Kallenberg, *Foundations*, Lemma 4.11. Mathlib has the weak topology on `ProbabilityMeasure` and Lévy's
continuity theorem (`ProbabilityMeasure.tendsto_iff_tendsto_charFun`), but not this.

Clause map (textbook clause; Lean form; difference and reason):
* "`μ_n ⇒ ν`": `Tendsto μ l (𝓝 ν)` in Mathlib's topology of weak convergence on `ProbabilityMeasure E`, along any nontrivial
  filter `l` (`[l.NeBot]`; for `l = ⊥` the hypotheses say nothing about `ν`; the paper's `|s| → ∞`
  through reals, proof of Theorem 1, is nontrivial).
* "`sup_n ∫ ‖x‖^q dμ_n < ∞`": `∀ᶠ a in l, ∫⁻ x, ofReal (‖x‖ ^ q) ∂μ_a ≤ ofReal C` (eventually suffices).
* "`f` continuous, `|f| ≤ K(1 + ‖x‖^p)`, `p < q`": as written (`p = 2`, `q = 4`, `f = |x|²` in the use).
* conclusion: `Integrable f ν ∧ Tendsto (∫ f dμ_a) l (𝓝 (∫ f dν))`.
* `E` any normed group with its Borel σ-algebra (the use is `ℝ³`, `EuclideanSpace ℝ (Fin 3)`).

Uses: (clause (iii) of Theorem 1, Theorem 2: "the fourth moments of `π^φ_s` are bounded
uniformly … so that `|x|²` is uniformly integrable and the second moments converge"), together with clause (ii) (weak convergence,
from Lévy's theorem in Mathlib ). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (ι : Type) (l : Filter ι) [l.NeBot]
    (μ : ι → ProbabilityMeasure E) (ν : ProbabilityMeasure E), Tendsto μ l (𝓝 ν) →
  ∀ (p q C : ℝ), 0 ≤ p → p < q →
    (∀ᶠ a in l, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂(μ a : Measure E) ≤ ENNReal.ofReal C) →
  ∀ (f : E → ℝ) (K : ℝ), Continuous f → (∀ x, |f x| ≤ K * (1 + ‖x‖ ^ p)) →
    Integrable f (ν : Measure E) ∧
      Tendsto (fun a => ∫ x, f x ∂(μ a : Measure E)) l (𝓝 (∫ x, f x ∂(ν : Measure E)))

/-- The hypotheses are satisfiable: a constant family converges weakly to its value. -/
example (E : Type) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] (ν : ProbabilityMeasure E) :
    Tendsto (fun _ : ℕ => ν) atTop (𝓝 ν) :=
  tendsto_const_nhds

end QD.WeakMomentConvergence
