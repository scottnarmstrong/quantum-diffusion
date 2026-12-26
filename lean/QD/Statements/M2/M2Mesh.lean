module

public import QD.Defs.M2.Localization
public import QD.Defs.M1.Transforms
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 6.15 (Choice of the horizon): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2Mesh

/-- **Lemma 6.15**.

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field (`c_* ∈ (0, 1/12]`), a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`.
  `C` depends only on `c_*` (default convention; it is the constant of (5.31)): `∃ C` after `c_*`, before the data.
* "Let `a ≥ 0`, `δ > 0` and `0 ≤ s_in < s_fin ≤ 1` with `a + 1 - s_fin > 0`": literally.
* "Let `𝒩 ⊂ [s_in, s_fin]` be a finite set containing `s_fin` and meeting every interval `[s, s+δ]` with `s_in ≤ s ≤ s_fin - δ`":
  `QD.IsHorizonMesh δ s_in s_fin 𝒩`.
* "For `s ∈ [s_in, s_fin]` let `s'` be the least point of `𝒩` with `s' ≥ s`": `s' = QD.nextHorizon 𝒩 s` (it exists since
  `s_fin ∈ 𝒩`, so `nextHorizon` is not the junk value).
* "For `s ≤ σ ≤ s'` let `D(σ)` be site matrices with both sums zero, differentiable in `σ`": `D : ℝ → Matrix Λ Λ ℂ` with
  `QD.HasZeroSums (D σ)` for `σ ∈ [s, s']`, and a derivative `D' σ` within `[s, s']` (one-sided at the ends), taken entrywise
  (`D` read in `Λ → Λ → ℂ`, whose norm is a Pi norm; all norms are equivalent in finite dimension).
* "`β, K ≥ 0` satisfy `‖D(s')‖_{1-s',a} ≤ β`, `‖∂_σ D(σ)‖ ≤ K` (`s ≤ σ ≤ s'`)": `QD.relNorm (QD.energyForm S (1 - s') a) (D s')
  ≤ ofReal β`, `QD.matOpNorm (D' σ) ≤ K`.
* Conclusions "`s' ≤ s + δ`" and ((6.34)) "`‖D(s)‖_{1-s,a} ≤ (1 + Cn²δ)β + (1 + Cn²)Kδ`": literally (in `ℝ≥0∞`).
* "For matrices `D(σ)` with arbitrary sums, the same hypotheses with the operator norm in the first one give
  `‖D(s)‖ ≤ β + Kδ`": a second conjunct with `‖D(s')‖ ≤ β`, no zero-sum hypothesis.

Satisfiable and not vacuous: `D` constant, `𝒩 = {s_fin}` with `δ = s_fin - s_in`; all relative norms are in `ℝ≥0∞`
(`∞` is not junk), and the derivative is asserted to exist (hypothesis), not read through `deriv`.

Uses: Lemma 10.7 Step 5 ("Lemma 6.15 with `a = η`", mesh spacing `(n+M)^{-k'}`).

Words of the paper's proof: `s' ≤ s + δ` from the meeting property; (5.31) applied to `D(s')` and `D(s) - D(s')`; the
mean value inequality; triangle inequality. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (a δ sIn sFin : ℝ), 0 ≤ a → 0 < δ → 0 ≤ sIn → sIn < sFin → sFin ≤ 1 → 0 < a + 1 - sFin →
  ∀ 𝒩 : Finset ℝ, IsHorizonMesh δ sIn sFin 𝒩 →
  ∀ s : ℝ, sIn ≤ s → s ≤ sFin →
  ∀ (D D' : ℝ → Matrix Λ Λ ℂ) (β K : ℝ), 0 ≤ β → 0 ≤ K →
    (∀ σ ∈ Set.Icc s (nextHorizon 𝒩 s),
      HasDerivWithinAt (fun t => (D t : Λ → Λ → ℂ)) (D' σ : Λ → Λ → ℂ) (Set.Icc s (nextHorizon 𝒩 s)) σ) →
    (∀ σ ∈ Set.Icc s (nextHorizon 𝒩 s), matOpNorm (D' σ) ≤ K) →
    nextHorizon 𝒩 s ≤ s + δ ∧
    ((∀ σ ∈ Set.Icc s (nextHorizon 𝒩 s), HasZeroSums (D σ)) →
      relNorm (energyForm (walkMatrix c Λ) (1 - nextHorizon 𝒩 s) a) (D (nextHorizon 𝒩 s)) ≤ ENNReal.ofReal β →
      relNorm (energyForm (walkMatrix c Λ) (1 - s) a) (D s) ≤
        ENNReal.ofReal ((1 + C * n ^ 2 * δ) * β + (1 + C * n ^ 2) * K * δ)) ∧
    (matOpNorm (D (nextHorizon 𝒩 s)) ≤ β → matOpNorm (D s) ≤ β + K * δ)

end QD.M2Mesh
