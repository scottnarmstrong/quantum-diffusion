module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 5.6: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Oscillation

/-- **Lemma 5.6**.

Setting as in `QD.M1Walk.Stmt` (box of aspect bound `A` and side bound `n`, (C3), `I = [a, b]`, the factor `C₀` of `h ≤ C₀ n`).
The conjugate pair (§5.2, §5.3): `z = E + iη`, `E ∈ I`, `η ∈ [0, 1]`, paired with `z̄`; `m₁ = msc(z)` and `m₂ = msc(z̄)`
(`scStieltjes` at `η > 0`; `mscBoundary E` and its conjugate at `η = 0`); `K_s^+ = walkKernel S s m₁ m₂`; `h = (τ + η)^{-1/2}`,
`τ + η > 0`.

Clause map (paper clause; Lean form; difference and reason):
* "There exists `ϑ ∈ (0, 1/2)` depending only on `c_*` and the aspect ratio bound": `∀ c_* A, ∃ ϑ, 0 < ϑ < 1/2`, before `I` and
  `C₀`.
* "such that, for `h ≤ Cn`": `∀ a b C₀, ∃ C > 0` (the constant of the bound, depending on `c_*, I, A, C₀` ), then
  `h ≤ C₀ n`.
* "and every `x, y ∈ Λ`, `‖(eₓ - e_y)ᵗ K_s^+‖₂ ≤ C√h min{1, ((1 + |x-y|_∞)/h)^ϑ}`": the Euclidean norm of the difference of the
  rows `x` and `y` of `K_s^+`.

Uses: Lemma 10.11 ("For the last term we use Lemma 5.6"); the weighted form
(5.18) is the text claim `WalkWeightedClaim`.

Not vacuous: hypotheses as in Lemma 5.5; at `x = y` the bound is `0 ≤ …`, and for `|x - y|_∞ ≥ h` it is (5.12). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ A : ℝ, 1 ≤ A →
  ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < 1 / 2 ∧
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ C₀ : ℝ, 0 < C₀ →
  ∃ C : ℝ, 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), ∀ lo hi : Fin 3 → ℤ, ∀ n : ℕ,
    lo ≤ hi → Λ = box lo hi → (∀ i, boxSide lo hi i ≤ n) → (∀ i, (n : ℝ) ≤ A * boxSide lo hi i) →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (1 - s) + η →
    let S := walkMatrix cf Λ
    let m₁ : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    let m₂ : ℂ := if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)
    let K := walkKernel S s m₁ m₂
    let h : ℝ := heightLength (1 - s) η
    h ≤ C₀ * n →
    ∀ x y : Λ,
      √(∑ w, ‖K x w - K y w‖ ^ 2) ≤ C * √h * min 1 (((1 + (supDist x.1 y.1 : ℝ)) / h) ^ ϑ)

end QD.M1Oscillation
