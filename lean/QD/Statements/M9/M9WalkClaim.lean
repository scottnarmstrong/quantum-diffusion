module

public import QD.Defs.Setting.Inputs

/-!
# Claim `M9WalkClaim` (decay of the reference kernels): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9WalkClaim

/-- **Claim `M9WalkClaim`** ((14.32)), §14.13: "For the reference matrices we use the walk estimate of
Lemma 5.5. For `h ≍ J ≤ n` it gives `|K_s(z₁, z₂)_{xy}| ≤ C(1 + |x - y|_∞)^{-1} exp(-c|x - y|_∞/J)`, also for
`((1 + J^{-2})Id - S)^{-1}`."

Clause map: standing (C3) with `c_*`; a bulk bound `|Re z| ≤ E_b < 2`; "`h ≍ J`": `A^{-1}J ≤ h ≤ AJ` with `h = (τ + η)^{-1/2}`
(`QD.heightLength`), `τ = 1 - s`; `J ≤ n`, a cube of side `n`; the reference `K_s(z₁, z₂) = QD.walkKernel S s m₁ m₂` for two
parameters of the common height `η ≥ 0` (upper or real), with `m₁ = msc(z₁)` and `m₂ ∈ {msc(z₂), conj msc(z₂)}` (both signs, as
used for `K⁺` and `K⁺⁺`); constants `∃ C c > 0` after `c_*, E_b, A`. Second conjunct: the entries of `((1 + J^{-2})Id - S)^{-1}`.
Not vacuous: parameters exist. Uses: Lemma 14.20, Lemma 14.19, Lemma 14.22, Lemma 14.18. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ Eb A : ℝ, 0 ≤ Eb → Eb < 2 → 1 ≤ A →
  ∃ C c' : ℝ, 0 < c' ∧
  ∀ (J : ℝ) (n : ℕ), 1 ≤ J → J ≤ n →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let S := walkMatrix c Λ
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    (∀ (s : ℝ) (z₁ z₂ : ℂ) (σ : Bool), 0 ≤ s → s ≤ 1 → |z₁.re| ≤ Eb → |z₂.re| ≤ Eb → 0 ≤ z₁.im → z₁.im = z₂.im →
      J / A ≤ heightLength (1 - s) z₁.im → heightLength (1 - s) z₁.im ≤ A * J →
      ∀ x y : Λ, ‖walkKernel S s (mOf z₁) (if σ then mOf z₂ else conj (mOf z₂)) x y‖ ≤
        C * (1 + (supDist x.1 y.1 : ℝ)) ⁻¹ * Real.exp (-c' * supDist x.1 y.1 / J)) ∧
    ∀ x y : Λ, ‖(((1 + J ^ (-2 : ℝ) : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - cplx S)⁻¹ x y‖ ≤
      C * (1 + (supDist x.1 y.1 : ℝ)) ⁻¹ * Real.exp (-c' * supDist x.1 y.1 / J)

end QD.M9WalkClaim
