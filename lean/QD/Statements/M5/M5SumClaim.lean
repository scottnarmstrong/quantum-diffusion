module

public import QD.Defs.M5.Linear

/-!
# Text claim `M5SumClaim` ((9.18): `ς` of products and sums): the exact statement

Source: §9.5.
-/

@[expose] public section

open scoped Matrix

namespace QD.M5SumClaim

/-- **Text claim `M5SumClaim`** ((9.18)), §9.5.

Clause map (paper clause; Lean form; difference and reason):

* "For compatible matrices, `ς(Z₁Z₂) ≤ ς(Z₁)ς(Z₂)`": for rectangular complex matrices `Z₁ : m × l`, `Z₂ : l × n` on finite types,
  `QD.varsigma (Z₁ * Z₂) ≤ QD.varsigma Z₁ * QD.varsigma Z₂`.
* "and, in the second inequality, for a sum with at most `q` singular values, `ς(Z₁ + Z₂) ≤ 2^q ς(Z₁)ς(Z₂)`": `Z₁, Z₂ : m × n`
  have at most `min(|m|, |n|)` nonzero singular values; the statement takes `q = min(|m|, |n|)`, the smallest admissible `q`
  (every larger `q` follows).

Satisfiable and not vacuous: `Z₁ = Z₂ = 0` (`ς(0) = 1`); `Z₁ = Z₂ = 2·Id₁` gives `ς(4) = 4 ≤ 2 · 2 · 2`.

Uses: Lemma 9.8 (`ς(iv Id) ≤ 2^M` and the upper bound of (9.21)), Proposition 9.1 (the Schur
formula for `𝒦`).

Words of the paper's proof: the exterior power formula (`‖⋀^k Z‖ = ∏_{j≤k} s_j(Z)`, proof of Proposition 9.3); factor the sum
through `Z₁ ⊕ Z₂` by duplicating the input and adding the outputs; the first and last maps have norm `√2`. -/
def Stmt : Prop :=
  (∀ (m l n : Type) [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l] [DecidableEq n]
      (Z₁ : Matrix m l ℂ) (Z₂ : Matrix l n ℂ), varsigma (Z₁ * Z₂) ≤ varsigma Z₁ * varsigma Z₂) ∧
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Z₁ Z₂ : Matrix m n ℂ),
    varsigma (Z₁ + Z₂) ≤ 2 ^ min (Fintype.card m) (Fintype.card n) * varsigma Z₁ * varsigma Z₂

end QD.M5SumClaim
