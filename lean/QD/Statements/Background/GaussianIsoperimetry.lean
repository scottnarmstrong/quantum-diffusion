module

public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.CDF

/-!
# The Gaussian isoperimetric inequality (Borell, Sudakov–Tsirelson), and the paper's instance of it

The inequality is proved, and the paper's radius `1 + √(8u)` is kept.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.GaussianIsoperimetry

/-- **Gaussian isoperimetry: `γ(A) ≥ Φ(a)` implies `γ(A_r) ≥ Φ(a + r)` for the open Euclidean `r`-neighbourhood `A_r`; in
particular `γ(A) > ¼` implies `γ(A_{1+√(8u)}) ≥ 1 - e^{-4u}`.**

Sources: C. Borell, *The Brunn–Minkowski inequality in Gauss space*, Invent. Math. 30 (1975); V. N. Sudakov and B. S.
Tsirelson, *Extremal properties of half-spaces for spherically invariant measures*, Zap. Nauchn. Sem. LOMI 41 (1974) (the two
works cited at the proof of Lemma 14.6); also M. Ledoux, *The concentration of measure phenomenon* (AMS, 2001), Ch. 2:
`Φ⁻¹(γ(A_r)) ≥ Φ⁻¹(γ(A)) + r` for Borel `A ⊆ ℝⁿ`, `r ≥ 0`, with `Φ` the standard normal distribution function.

The paper's sentences (proof of Lemma 14.6): "Write `H = Lξ` with a standard Gaussian vector `ξ` … The set
of `ξ` for which `Lξ` passes the strict inequalities has probability greater than `1/4`, which exceeds the standard Gaussian
measure of `(-∞, -1]`. By the Gaussian isoperimetric inequality [Borell; Sudakov–Tsirelson], its neighborhood of radius
`1 + √(8u)` has probability at least `1 - e^{-4u}`. Outside probability `e^{-4u}` there is therefore `ζ` with
`|ζ| ≤ 1 + √(8u)` such that `H - Lζ` passes the strict inequalities".

Clause map (source clause; Lean form; difference and reason):
* "a standard Gaussian vector `ξ`" in finite dimension: `stdGaussianVec κ` (independent standard real Gaussians indexed
  by a finite type `κ`; the carrier is `κ → ℝ`). `κ : Type` (universe `0`, as every use). Ledoux states `ℝⁿ`; `κ` is a finite
  index set, the same up to the reindexing `κ ≃ Fin n`, which preserves the product measure and the Euclidean distance.
* "Borel `A`": `NullMeasurableSet A (stdGaussianVec κ)` (measurable in the completion; Borel sets are the case used). For a
  non-measurable `A`, `γ A` is an outer measure and the inequality is not claimed.
* "`Φ`": `cdf (gaussianReal 0 1)`, Mathlib's distribution function of `N(0,1)`; the hypothesis `Φ(a) ≤ γ(A)` is the form of
  `Φ⁻¹(γ(A)) ≥ a` that needs no inverse (and is vacuous-free at `γ(A) ∈ {0, 1}`).
* "the `r`-neighbourhood `A_r`, Euclidean": `{x | ∃ y ∈ A, √(∑ᵢ (xᵢ - yᵢ)²) < r}`, the **open** neighbourhood, written with
  the Euclidean distance because the default metric on `κ → ℝ` is the sup metric. It is open, hence measurable. The closed
  neighbourhood contains it, so the open form is the stronger conclusion, and it is still true: it is the union of the closed
  neighbourhoods of radius `s < r`, and `Φ` is continuous. Hence `0 < r` (the open `0`-neighbourhood is empty).
* "`Φ⁻¹(γ(A_r)) ≥ Φ⁻¹(γ(A)) + r`": `ofReal (Φ (a + r)) ≤ γ A_r`.
* The paper's instance (second conjunct), with the paper's constant: "probability greater than `1/4`":
  `ofReal (1/4) < γ A`; "neighborhood of radius `1 + √(8u)` has probability at least `1 - e^{-4u}`": for every `u ≥ 0`,
  `ofReal (1 - e^{-4u}) ≤ γ A_{1+√(8u)}`. The paper assumes `1 ≪ u`; the bound holds for every `u ≥ 0`, which is stated. It
  follows from the first conjunct with `a = -1` (`Φ(-1) < ¼`) and `1 - Φ(t) ≤ e^{-t²/2}` at `t = √(8u)`; it is included so that
  Lemma 14.6 reads the paper's sentence as it is. "there is `ζ` with `|ζ| ≤ 1 + √(8u)` and `ξ - ζ ∈ A`" is membership in
  the open neighbourhood (`ζ = ξ - y`, `|ζ| < 1 + √(8u)`).

Uses: proof of Lemma 14.6, the only use; through Lemma 14.6 it reaches
Lemma 14.7 and the induction of §14.

Satisfiable hypotheses and non-vacuity: `A = univ` satisfies both hypotheses (example below); the neighbourhood is then
everything. The conclusions are inequalities of measures of explicit sets, with no junk value. -/
def Stmt : Prop :=
  (∀ (κ : Type) [Fintype κ] (A : Set (κ → ℝ)), NullMeasurableSet A (stdGaussianVec κ) →
    ∀ a r : ℝ, 0 < r → ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ stdGaussianVec κ A →
      ENNReal.ofReal (cdf (gaussianReal 0 1) (a + r)) ≤
        stdGaussianVec κ {x : κ → ℝ | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < r}) ∧
  ∀ (κ : Type) [Fintype κ] (A : Set (κ → ℝ)), NullMeasurableSet A (stdGaussianVec κ) →
    ENNReal.ofReal (1 / 4) < stdGaussianVec κ A →
    ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (1 - Real.exp (-(4 * u))) ≤
        stdGaussianVec κ {x : κ → ℝ | ∃ y ∈ A, √(∑ i, (x i - y i) ^ 2) < 1 + √(8 * u)}

/-- The hypotheses are satisfiable: the whole space has standard Gaussian measure `1 > ¼`. -/
example : NullMeasurableSet (Set.univ : Set (Fin 2 → ℝ)) (stdGaussianVec (Fin 2)) ∧
    ENNReal.ofReal (1 / 4) < stdGaussianVec (Fin 2) Set.univ := by
  refine ⟨MeasurableSet.univ.nullMeasurableSet, ?_⟩
  rw [stdGaussianVec, measure_univ]
  norm_num

end QD.GaussianIsoperimetry
