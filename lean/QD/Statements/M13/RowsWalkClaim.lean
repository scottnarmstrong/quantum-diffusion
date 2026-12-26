module

public import QD.Defs.M13.RowsEvent

/-!
# Claim `RowsWalkClaim` (the walk kernel at all sign choices, (18.4)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.RowsWalkClaim

/-- **Claim `RowsWalkClaim`**, §18.1.

"For `h ≤ n` and all sign choices at a common absolute imaginary part, (5.11) gives
`|K_s(z₂, z₁)_{xy}| ≤ C(1 + |x - y|_∞)^{-1} exp(-c|x - y|_∞/h)`."

Clause map (paper clause; Lean form; difference and reason):

* The setting of §18: `c_*`, a bulk interval `[a, b] ⊂ (-2, 2)` (the constants "depend on the bulk intervals"),
  `∃ C c > 0`, then every cube `Λ` of side `n`, every field (C3) and `S = walkMatrix c Λ`.
* "all sign choices at a common absolute imaginary part": upper representatives `z₁, z₂` with `Re z_i ∈ [a, b]` and
  `Im z₁ = Im z₂ = η ∈ [0, 1]`, signs `up₁, up₂`; the semicircle values `QD.M13.signedMsc` (`msc(z)` or its value at `z̄`, the
  boundary values at `η = 0`); `K_s(z₂, z₁) = walkKernel S s m₂ m₁` (5.6) in the order of (18.6).
* "`h ≤ n`": `h = heightLength (1 - s) η`, `0 ≤ s ≤ 1`, `(1 - s) + η > 0`.
* the matrix `λ - sS` is invertible (`walkKernel` is its inverse), so the bound is not read at a junk inverse.

Not vacuous: cubes, fields and parameters exist; the conclusion bounds every entry.

Uses: Lemma 18.4 (the bound for `K_s`).

Words of the paper's proof: (5.11) of Lemma 5.5 with `h ≤ n`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ s η : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η → heightLength (1 - s) η ≤ n →
  ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → z₁.im = η → z₂.im = η → ∀ up₁ up₂ : Bool,
    let S := walkMatrix cf Λ
    let m₁ := M13.signedMsc up₁ z₁
    let m₂ := M13.signedMsc up₂ z₂
    IsUnit (walkLambda m₂ m₁ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
    ∀ x y : Λ, ‖walkKernel S s m₂ m₁ x y‖ ≤
      C / (1 + (supDist x.1 y.1 : ℝ)) * Real.exp (-c * (supDist x.1 y.1 : ℝ) / heightLength (1 - s) η)

end QD.RowsWalkClaim
