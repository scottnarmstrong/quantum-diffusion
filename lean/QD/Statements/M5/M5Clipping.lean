module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# Lemma 9.12 (Lemma 9.12, Positive clipping): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Clipping

/-- **Lemma 9.12**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `Φ, Ψ, Υ` be Hermitian matrices of the same size": complex square matrices on a finite type `n`, `IsHermitian`.
* "with `Φ ⪰ 0`, `0 ⪯ Ψ ⪯ Φ + Υ` and `rank Υ ≤ k`": `Φ.PosSemidef`, `Ψ.PosSemidef`, `(Φ + Υ - Ψ).PosSemidef`, `Υ.rank ≤ k`.
* "Then there exists `Ψ'` with `0 ⪯ Ψ' ⪯ Φ` and `Ψ' ⪯ Ψ`": `Ψ'.PosSemidef` (hence Hermitian), `(Φ - Ψ').PosSemidef`,
  `(Ψ - Ψ').PosSemidef`.
* "such that `rank(Ψ - Ψ') ≤ k`, `Tr(Ψ - Ψ') ≤ (k Tr(Ψ²))^{1/2}`" ((9.33)): `(Ψ - Ψ').rank ≤ k` and
  `Re Tr(Ψ - Ψ') ≤ √(k Re Tr(Ψ²))` (both traces are real, the matrices being Hermitian).

Satisfiable and not vacuous: `Υ = 0`, `Ψ = Φ = Id`, `k = 0` (then `Ψ' = Ψ`).

Uses: Proposition 13.2 (§13, with `Φ = ℓ_in [Im G₁]_obs`), Lemma 13.14, Lemma 14.8 (§14). All use exactly this form.

Words of the paper's proof: for `Φ ≻ 0`, `Ψ' = Φ^{1/2} min(Id, Φ^{-1/2}ΨΦ^{-1/2}) Φ^{1/2}`; min–max on the kernel of
`Φ^{-1/2}ΥΦ^{-1/2}`; Cauchy–Schwarz on the nonzero eigenvalues; for singular `Φ`, `Φ + ε Id` and a convergent subsequence. -/
def Stmt : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (Φ Ψ Υ : Matrix n n ℂ) (k : ℕ),
    Φ.IsHermitian → Ψ.IsHermitian → Υ.IsHermitian → Φ.PosSemidef → Ψ.PosSemidef → (Φ + Υ - Ψ).PosSemidef → Υ.rank ≤ k →
    ∃ Ψ' : Matrix n n ℂ, Ψ'.PosSemidef ∧ (Φ - Ψ').PosSemidef ∧ (Ψ - Ψ').PosSemidef ∧ (Ψ - Ψ').rank ≤ k ∧
      (Ψ - Ψ').trace.re ≤ √(k * (Ψ * Ψ).trace.re)

end QD.M5Clipping
