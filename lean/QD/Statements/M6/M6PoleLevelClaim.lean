module

public import QD.Defs.M6.Profiles
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# New text claim `M6PoleLevelClaim` (the level `λ_{xy}` of (10.9) exists, is unique and smooth): the exact statement

Source: §10.2. 

`‖·‖` on matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance `Matrix.Norms.L2Operator`), used for smoothness.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6PoleLevelClaim

/-- **New text claim `M6PoleLevelClaim`**, §10.2.

`𝒦 = 𝒦_{xy} = p(x,y)⁻¹ dilation(G_{xy})` is a positive multiple `r • dilation B` of the Hermitian dilation of an `M × M` block `B`
(`Fin M ⊕ Fin M`; `QD.M6.scaledDilation` is of this form), `C_op > 16`, `M ≥ 1`; `λ` is a level for `𝒦` when
`QD.M6.IsPoleLevel C_op 𝒦 λ`: `λ > ‖𝒦‖` and `(2M)⁻¹ Tr(λ - 𝒦)^{-2} = (C_op/16)^{-2}` ((10.9)).

Clause map (paper clause; Lean form; difference and reason):

* "Given `C_op > 16`, let `λ_{xy} > ‖𝒦_{xy}‖` solve (10.9). The left side decreases strictly from infinity to zero": the level exists
  and is unique (`∃!`; the definition `QD.M6.IsPoleLevel` is a predicate, so these are needed for `λ_{xy}` to be the paper's object).
* "The solution is smooth in the matrix entries": a function `F` of the block `B` with `IsPoleLevel C_op (dilation B) (F B)` for every
  `B`, `C^∞` as a map of real vector spaces (`ContDiff ℝ ∞`); the level of `r • dilation B = dilation (r • B)` is `F (r • B)`, so the
  level of `𝒦_{xy}` is `F (p(x,y)⁻¹ G_{xy})`, smooth in the entries of `G_{xy}` and in `p`.
* the first version asserted these clauses for every Hermitian `𝒦`, which is false
  (`M = 1`, `C_op = 32`, `𝒦 = -2·1` has no level). The paper's argument uses that the spectrum of `𝒦_{xy}` is the singular values of
  `G_{xy}/p(x,y)` and their negatives (§10.2); the clauses are now stated for `𝒦 = r • dilation B`, `r > 0`, its users' case.
* "Jensen's inequality and comparison with the largest eigenvalue give `C_op/16 ≤ λ_{xy} ≤ C_op/16 + ‖𝒦_{xy}‖`": literally
  (`QD.matOpNorm`).
* "In particular, `λ_{xy} ≤ C_op` implies `‖G_{xy}‖ ≤ C_op p(x,y)`": for `𝒦 = QD.M6.scaledDilation C_pr q h G x y` with `C_pr, q, h > 0`.

Satisfiable and not vacuous: `B = 0`, `λ = C_op/16` (`QD/Defs/M6/Examples.lean`).

Uses: `QD.M6.StoppingBounds` (the bound `λ_{xy} ≤ C_op`), Lemma 10.10 (the Itô formula for `λ`), Lemma 10.5, Lemma 10.8 (through
`‖G_{xy}‖ ≤ C_op p(x,y)`).

Words of the paper: the spectrum of `𝒦` is the singular values of `G_{xy}/p(x,y)` and their negatives; strict monotonicity and limits;
the implicit function theorem; Jensen; `‖dilation Z‖ = ‖Z‖`. -/
def Stmt : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ Cop : ℝ, 16 < Cop →
    (∀ (r : ℝ) (B : Matrix (Fin M) (Fin M) ℂ), 0 < r →
      let K : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ := ((r : ℝ) : ℂ) • dilation B
      (∃! lam : ℝ, M6.IsPoleLevel Cop K lam) ∧
      ∀ lam : ℝ, M6.IsPoleLevel Cop K lam → Cop / 16 ≤ lam ∧ lam ≤ Cop / 16 + matOpNorm K) ∧
    (∃ F : Matrix (Fin M) (Fin M) ℂ → ℝ,
      (∀ B : Matrix (Fin M) (Fin M) ℂ, M6.IsPoleLevel Cop (dilation B) (F B)) ∧ ContDiff ℝ (⊤ : ℕ∞) F) ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (Cpr q h : ℝ), 0 < Cpr → 0 < q → 0 < h →
    ∀ (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (lam : ℝ),
      M6.IsPoleLevel Cop (M6.scaledDilation Cpr q h G x y) lam → lam ≤ Cop →
      matOpNorm (block G x y) ≤ Cop * profile Cpr q h x.1 y.1

end QD.M6PoleLevelClaim
