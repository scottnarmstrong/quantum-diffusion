module

public import QD.Defs.M9.Tests

/-!
# Claim `ExistSquareCutoff` (square partitions of unity with bounded overlap exist): the exact statement
-/

@[expose] public section

namespace QD.ExistSquareCutoff

/-- **Claim `ExistSquareCutoff`**, §14.10: "Choose real cutoffs `ψ_i` with `∑_i ψ_i² = 1` supported in
boxes of radius `2a`, of Lipschitz constant `C/a` and with bounded overlap of the boxes `Q_i'` of radius `5a` with the same centers.
One can normalize products of coordinate tents at spacing comparable to `a` by the square root of the sum of their squares."

Clause map (paper clause; Lean form; difference and reason):
* "with … constant `C`", "bounded overlap": one absolute constant `C` (`∃ C` first) for both the Lipschitz constant `C/a` and the
  overlap bound, as in `QD.IsSquareCutoffFamily Λ a C ψ c`. Lemma 14.15 takes the constant `C_cut` of the family universally
  (`∀ C_cut, ∃ C …`), so one absolute constant is what its users need.
* the length `a`: in §14.7 `a ∈ [J^{1.02}, J^{1.04}]`, so `a ≥ 1`; the statement holds for every `a ≥ 1`.
* the set: every finite set `Λ` of sites (the paper's cube `cube a₀ n`); `∑ ψ_i² = 1` is asked on `Λ`.
* "Choose real cutoffs": `∃` a finite index type `ι`, cutoffs `ψ : ι → ℤ³ → ℝ` and centers `c : ι → ℝ³` with
  `IsSquareCutoffFamily Λ a C ψ c`.

Not vacuous: the hypotheses hold at the paper's parameters.

Uses: Lemma 14.15 (it takes every family with `IsSquareCutoffFamily Λ A C_cut ψ c`), and through it
Lemma 14.14: its users must exhibit one family.

Words of the justification: coordinate tents `∏ⱼ max(0, 1 - |xⱼ - a kⱼ|/a)`, `k ∈ ℤ³`, sum to one; at most eight are nonzero at a
point, so the sum of squares is at least `1/8`; normalize by its square root. -/
def Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∀ Λ : Finset (Fin 3 → ℤ),
    ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → (Fin 3 → ℤ) → ℝ) (c : ι → Fin 3 → ℝ), IsSquareCutoffFamily Λ a C ψ c

end QD.ExistSquareCutoff
