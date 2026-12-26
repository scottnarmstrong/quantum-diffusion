module

public import QD.Defs.M1.Shifted
public import QD.Defs.M3.Families
public import QD.Defs.Setting.Lengths

/-!
# Claim `M3HdruleClaim`: the exact statement

Source: §7.2.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3HdruleClaim

/-- **Claim `M3HdruleClaim`**, §7.2 ("Both (7.15) and (7.16) give `γ₁ ≥ h̃ ≥ h` and `γ_j = γ₁^j` through the order
of the family").

Clause map: for the continuation (`L = J ≥ 2`, `s ≥ s_J`, `h̃ = h`, family constant `C' ≥ 1`, i.e. `C_d` or `C_fam`, and the exponent
`10⁻⁸` of the base family or `8` of a further family, `QD.M3.familyLength`), `γ₁ = h_d ≥ h` and `γ_j = γ₁^j` for every `j` (hence
through the order); with jumps (`L ≥ 2`, `s < 1`, `h̃ = τ^{-1/2}`, `q_* ≥ 1`, `QD.M3.jumpDenominators`), `γ₁ ≥ h̃ ≥ h` and `γ_j = γ₁^j`
for `j ≤ q_*`, the order of the family.

Uses: Lemma 8.16, Lemma 8.13, Lemma 8.15, Lemma 8.12. Not vacuous: explicit formulas.
Words of the proof: `max(C', ·) ≥ 1`; `L^{2·10⁻⁸} ≥ 1`, `(j - q_*)₊ = 0` and `(j!)^0 = 1` for `j ≤ q_*`; `τ ≤ τ + η`. -/
def Stmt : Prop :=
  -- the tests for the continuation, (7.15), for the base exponent `10⁻⁸` and the further exponent `8`
  (∀ (J η s C' : ℝ), 2 ≤ J → 0 ≤ η → timeOf J ≤ s → s ≤ 1 → 0 < 1 - s + η → 1 ≤ C' →
    ∀ a ∈ ({M3.baseLengthExp, M3.furtherLengthExp} : Set ℝ),
      let h := heightLength (1 - s) η
      let γ := M3.familyDenominators (M3.familyLength C' a J h (heightLength (1 - timeOf J) η))
      h ≤ γ 1 ∧ ∀ j : ℕ, γ j = γ 1 ^ j) ∧
  -- the tests with jumps, (7.16)
  ∀ (L η s : ℝ) (qstar : ℕ), 2 ≤ L → 0 ≤ η → s < 1 → 1 ≤ qstar →
    let h := heightLength (1 - s) η
    let ht := heightLength (1 - s) 0
    let γ := M3.jumpDenominators L ht qstar
    ht ≤ γ 1 ∧ h ≤ ht ∧ ∀ j ≤ qstar, γ j = γ 1 ^ j

end QD.M3HdruleClaim
