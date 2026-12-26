module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4FamiliesClaim`: the exact statement

Source: §8.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4FamiliesClaim

/-- **Claim `M4FamiliesClaim`**, §8.1 ("In both systems `γ₁ ≥ h̃ ≥ h`, and `γ_j = γ₁^j` for `j ≤ q`, the
order of the family").

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "`γ₁ ≥ h̃ ≥ h`": `h̃ ≤ γ₁`, `h ≤ h̃`; "`γ_j = γ₁^j` for `j ≤ q`": `∀ j ≤ ordOf F`; for every family of the system (`F ∈ Fams`)
at the current time `s`. The constants `C_d ≥ 1`, `C_fam ≥ C_d` (system conditions) make `h_d ≥ h`; with jumps `L ≥ 2` and
`(j - q_*)₊ = 0` for `j ≤ q_*`.

Uses: Lemma 8.16, Lemma 8.13, Lemma 8.15, Lemma 8.14 (`γ_{|k₂|}⁻¹ ≤ h⁻¹`, `γ_{|k|} = γ_q^ϑ`, (8.20)).
Not vacuous: the setting is satisfiable (`QD/Defs/M4/Examples.lean`). Words of the proof: (7.15), (7.16), `C_d ≥ 1`, `τ ≤ τ + η`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ),
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, 2 ≤ L →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s₀ sIn sFin s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → sFin ≤ 1 → (η = 0 → sFin < 1) → sIn ≤ s → s ≤ sFin →
  ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ (cont : Bool) (J : ℝ) (fc : List ℝ) (qmax : ℕ),
    let further : List (ℕ × ℝ) := fo.zip fc
    fc.length = fo.length →
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ M3.lengthR L ν₀ ∧ qpol = 10 ^ 9 ∧ IsRangeOne H' ∧ 1 ≤ qstar ∧
      1 ≤ Cd ∧ ∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) →
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ sFin < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax) →
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let htf : ℝ → ℝ := fun t => if cont then hf t else heightLength (1 - t) 0
    let h := hf s
    let ht := htf s
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let Fams : Set (Option (ℕ × ℝ)) := {F | F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')}
    let γf : Option (ℕ × ℝ) → ℝ → ℕ → ℝ := fun F t => match F with
      | none => if cont then M3.familyDenominators (hdf t) else M3.jumpDenominators L (htf t) qstar
      | some F' => M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf t) hJ)
    let ordOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => qstar
      | some F' => F'.1
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    ∀ F ∈ Fams, ht ≤ γf F s 1 ∧ h ≤ ht ∧ ∀ j ≤ ordOf F, γf F s j = γf F s 1 ^ j

end QD.M4FamiliesClaim
