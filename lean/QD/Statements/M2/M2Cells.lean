module

public import QD.Defs.M1.Walk

/-!
# Lemma 6.13 (Expansion about cell means): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2Cells

/-- **Lemma 6.13** ((6.31); proof Lemma 6.13).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: a cube `Λ` of side `n`. The identity does not involve the walk or the conductances, so (C3)
  is not written (it would be an unused hypothesis; the lemma is pure algebra).
* "Let `Z = Zᵗ` with `Z𝟙 = 0`": `Z : Matrix Λ Λ ℂ`, `Zᵀ = Z` (no conjugation), `Z *ᵥ 𝟙 = 0`. Complex entries (the paper's `Z`
  is real or complex; the identity holds over any commutative ring).
* "Let `Z_{QQ'}` be its blocks on a partition of `Λ`": `𝒢 : Finpartition Λ`; cells `Q ∈ 𝒢.parts`; a block pairing is a sum
  over `x ∈ Q`, `y ∈ Q'`.
* "let `f₀` be constant on each cell, with value `f₀(Q)`": a function `f₀ : Finset ℤ³ → ℂ` of the cell; the vector `f₀` takes
  the value `f₀(𝒢.part x)` at `x`.
* "`w_Q` and `𝟙_Q` the restrictions of `f - f₀` and of `𝟙` to `Q`": inside the sums, `f x - f₀(Q)` for `x ∈ Q`, and `1`.
* ((6.31)) "`fᵗZf = ∑_{Q,Q'} w_Qᵗ Z_{QQ'} w_{Q'} + 2∑_{Q,Q'} w_Qᵗ Z_{QQ'} 𝟙_{Q'} (f₀(Q') - f₀(Q))
  - ½ ∑_{Q,Q'} 𝟙_Qᵗ Z_{QQ'} 𝟙_{Q'} (f₀(Q') - f₀(Q))²`": literally, for every `f : Λ → ℂ` (bilinear `fᵗZf`, no conjugation).

Satisfiable and not vacuous: `Z = 1 - S` for any walk matrix (symmetric, zero row sums), any partition.

Uses: Lemma 14.14 (§14.10).

Words of the paper's proof: expand about `f₀`; zero row sums in the cross term; row and column sums in the last term. -/
def Stmt : Prop :=
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ Z : Matrix Λ Λ ℂ, Zᵀ = Z → Z *ᵥ (fun _ => 1) = 0 →
  ∀ (𝒢 : Finpartition Λ) (f₀ : Finset (Fin 3 → ℤ) → ℂ) (f : Λ → ℂ),
    f ⬝ᵥ (Z *ᵥ f) =
      (∑ Q ∈ 𝒢.parts, ∑ Q' ∈ 𝒢.parts, ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q',
          (f x - f₀ Q) * Z x y * (f y - f₀ Q')) +
        2 * (∑ Q ∈ 𝒢.parts, ∑ Q' ∈ 𝒢.parts, ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q',
          (f x - f₀ Q) * Z x y * (f₀ Q' - f₀ Q)) -
        (1 / 2 : ℂ) * ∑ Q ∈ 𝒢.parts, ∑ Q' ∈ 𝒢.parts, ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q',
          Z x y * (f₀ Q' - f₀ Q) ^ 2

end QD.M2Cells
