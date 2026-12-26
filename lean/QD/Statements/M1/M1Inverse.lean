module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 5.4: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1Inverse

/-- **Lemma 5.4**.

Standing assumptions of §5 as in `QD.Stability.Stmt` (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`, `H'`
Hermitian, `s ∈ [0, 1]`, `τ = 1 - s`).

Clause map (paper clause; Lean form; difference and reason):
* "On the positive branch with `η ≥ 0`": the parameter `z = E + iη`, `η ≥ 0`; `g` is the upper solution if `η > 0`
  (`IsUpperSolution`) and the positive branch at `E` if `η = 0` (`IsPositiveBranch`, which includes `s < 1`).
* "let `v = Im g` and `ϱ := max v / min v`": stated for every `ϱ` with `vₓ ≤ ϱ v_y` for all `x, y`; the least such `ϱ` is
  `max v / min v` (as `v > 0`), so the two forms are equivalent; this avoids `Finset.sup'` on a possibly empty index type.
  Added conclusion: `v > 0` (from Proposition 5.1/Lemma 5.2; it makes `ϱ` meaningful).
* "If `‖τ X_s^{++} S‖ ≤ 1/2`": `matOpNorm (τ • (twoRes G G * S)) ≤ 1/2` (Euclidean operator norm, §5).
* "`max{‖(Id - τX_s^{++}S)⁻¹‖_{∞→∞}, ‖·‖_{1→1}} ≤ ⌈log₂(|Λ|+1)⌉ ϱ + 1`": the largest absolute row sum and the largest absolute
  column sum of `A⁻¹`, written as bounds on every row and every column sum; `⌈log₂(|Λ| + 1)⌉` is
  `Int.ceil (Real.logb 2 (card Λ + 1))`.
  Added conclusion: `IsUnit (1 - τX_s^{++}S)` (implied by the hypothesis; the paper's inverse presupposes it; rules out Lean's junk
  inverse).

Uses: Lemma 14.2 ("since `n³ + 1 ≤ (n+1)³`"), Lemma 7.2 (`ϱ ≤ R⁴`),
Lemma 11.4, Lemma 13.7 (row and column sums).

Not vacuous: at `H' = 0`, `s = 0`, the upper solution `msc(z)𝟙` gives `X^{++} = msc(z)² Id` and the hypothesis holds when
`|msc(z)|² ≤ 1/2`; `ϱ = 1`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E η : ℝ, 0 ≤ η →
  ∀ g : Λ → ℂ,
    ((0 < η ∧ IsUpperSolution H' (walkMatrix c Λ) s ⟨E, η⟩ g) ∨
      (η = 0 ∧ IsPositiveBranch H' (walkMatrix c Λ) s E g)) →
    let S := walkMatrix c Λ
    let G := shiftedResolvent H' S s ⟨E, η⟩ g
    let Y : Matrix Λ Λ ℂ := ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)
    let A : Matrix Λ Λ ℂ := 1 - Y
    matOpNorm Y ≤ 1 / 2 →
    let bound : ℝ → ℝ := fun ϱ => (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) * ϱ + 1
    IsUnit A ∧ (∀ x, 0 < (g x).im) ∧
      ∀ ϱ : ℝ, (∀ x y, (g x).im ≤ ϱ * (g y).im) →
        (∀ x, ∑ y, ‖A⁻¹ x y‖ ≤ bound ϱ) ∧ (∀ y, ∑ x, ‖A⁻¹ x y‖ ≤ bound ϱ)

end QD.M1Inverse
