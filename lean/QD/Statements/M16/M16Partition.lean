module

public import QD.Defs.Observables.Laws

/-!
# Lemma 22.5 (Approximation by a partition): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.M16Partition

/-- **Lemma 22.5**.

Quantifier order: `∃ C ζ, ∀ R ≥ 2, ∃ U, ∀ μ μ'`. **Reading:** one could write "∀R≥2 ∃C"; the paper's `C` multiplies
the powers `R^{-1}`, `R⁶` and is meaningful only when independent of `R` (the users take `R = r^b`, proof of Proposition 22.2), and the
proof gives an absolute `C` and one function `ζ` ("translates of one smooth function"), so `C` and `ζ` come before `R`.

Clause map (paper clause; Lean form; difference and reason):

* "For `R ≥ 2`": `∀ R : ℝ, 2 ≤ R`.
* "a family of at most `CR⁶` nonnegative functions `ζ_Q² ≤ 1`, translates of one smooth function dilated to scale `R^{-1}`":
  one smooth `ζ : R3 → ℝ` of compact support (`ContDiff ℝ ∞ ζ`, `HasCompactSupport ζ`, `|ζ| ≤ 1` "a
  translate of a fixed smooth function of compact support dilated by `R^{-1}`"), a finite set `U ⊆ R3` of centres with `#U ≤ C R⁶`, and
  `ζ_Q(x) = ζ(R(x - u_Q))` for `u_Q ∈ U`; the family is `{ζ_Q²}`. The paper's notation `ζ_Q²` (proof Lemma 22.5, normalization
  `∑ζ_Q² = 1`) is kept: `ζ_Q` is the dilated translate and its square is the member of the family.
* "supported in the ball of radius `3R` about the origin": `tsupport ζ_Q ⊆ closedBall 0 (3R)` for each `Q`.
* "such that for probability measures `μ, μ'` on `ℝ³`" (22.3): `IsProbabilityMeasure μ, μ'`, and
  `d_BL(μ,μ') ≤ C R^{-1} + 2 μ'({|x| > 2R}) + C R⁶ max_Q |∫ ζ_Q² d(μ - μ')|`. The maximum over the finite family is written as:
  for every `m` bounding all `|∫ζ_Q² dμ - ∫ζ_Q² dμ'|`, the inequality holds with `m` (equivalent; the empty family gives `0`).
  `μ'({|x| > 2R})` is `(μ' {x | 2R < ‖x‖}).toReal` (finite for a probability measure). The integrands are bounded and continuous,
  so the integrals are not junk.

Not vacuous: `C` large and any `R ≥ 2` admit the family of the proof; the hypotheses on `μ, μ'` hold for `μ = μ' = δ₀`.

Uses: Proposition 22.2 and Proposition 22.3 (common proof, Step 5, proof of Proposition 22.2: `R = r^b`, `b = β/200`, Fourier inversion
of `ζ_Q²`).

Words of the paper's proof: cubes of side `R^{-1}` with centres in `R^{-1}ℤ³`; normalize `∑_Q ζ_Q² = 1`; retain the functions whose
supports meet the ball of radius `2R`; Lipschitz tests vary by `R^{-1}` on each support; the total masses agree. -/
def Stmt : Prop :=
  ∃ (C : ℝ) (ζ : R3 → ℝ), ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ x, |ζ x| ≤ 1) ∧
  ∀ R : ℝ, 2 ≤ R →
  ∃ U : Finset R3, (U.card : ℝ) ≤ C * R ^ 6 ∧
    (∀ u ∈ U, tsupport (fun x : R3 => ζ (R • (x - u))) ⊆ Metric.closedBall 0 (3 * R)) ∧
    ∀ μ μ' : Measure R3, IsProbabilityMeasure μ → IsProbabilityMeasure μ' →
    ∀ m : ℝ, (∀ u ∈ U, |∫ x, ζ (R • (x - u)) ^ 2 ∂μ - ∫ x, ζ (R • (x - u)) ^ 2 ∂μ'| ≤ m) →
      dBL μ μ' ≤ C * R⁻¹ + 2 * (μ' {x | 2 * R < ‖x‖}).toReal + C * R ^ 6 * m

end QD.M16Partition
