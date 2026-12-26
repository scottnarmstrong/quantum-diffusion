module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Text claim `WalkWeightedClaim` ((5.18)): the exact statement

Source: §5.3.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.WalkWeightedClaim

/-- **Text claim `WalkWeightedClaim`** ((5.18)), §5.3.

Setting as in `QD.M1Oscillation.Stmt` (the conjugate pair, `h ≤ C₀ n`).

Clause map (paper clause; Lean form; difference and reason):
* "For complex coefficients `u_y`, subtracting the row at `x` from every row and using (5.12) and (5.16)":
  the exponent is that of Lemma 5.6; as a statement of its own: `∃ ϑ ∈ (0, 1/2)` depending only on `c_*` and the aspect
  bound (the paper's `ϑ` is one such; the claim holds for it).
* "`‖∑_y u_y e_yᵗ K_s^+‖₂ ≤ C√h(|∑_y u_y| + h^{-ϑ} ∑_y |u_y|(1 + |x-y|_∞)^ϑ)`": for every `x ∈ Λ` and every complex `u`.

Uses: none recorded (not below a main theorem). The weighted combination is the form of the proof of Lemma 10.11 if Lemma 10.11
needs it with its own `ϑ`.

Not vacuous: hypotheses as in Lemma 5.6. -/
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
    ∀ x : Λ, ∀ u : Λ → ℂ,
      √(∑ w, ‖∑ y, u y * K y w‖ ^ 2) ≤
        C * √h * (‖∑ y, u y‖ + h ^ (-ϑ) * ∑ y, ‖u y‖ * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ)

end QD.WalkWeightedClaim
