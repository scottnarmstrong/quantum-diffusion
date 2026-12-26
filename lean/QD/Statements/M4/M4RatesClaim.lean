module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Data

/-!
# Claim `M4RatesClaim`: the exact statement

Source: §8.5.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4RatesClaim

/-- **Claim `M4RatesClaim`**, §8.5 ((8.25)).

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "`(log h)' = h²/2`, `(log h̃)' = h̃²/2` with jumps, and `(log h_d)' ≥ (3/8)h²` for the continuation … thus in both systems,
almost everywhere, `(log γ_{|k|})' ≥ (3/8)|k|h̃²`": stated integrated on `[s_in, s_fin]` (the derivatives exist only almost
everywhere: `h_d` is a maximum): `log h(t₂) - log h(t₁) = ∫h²/2`, the same for `h̃` with jumps, `∫(3/8)h² ≤ log h_d(t₂) - log h_d(t₁)` for
`h_d` of every family constant `C' ≥ 1` (base and further exponents), and for every family and every `j`,
`γ_j > 0` and `∫(3/8)jh̃² ≤ log γ_j(t₂) - log γ_j(t₁)`; integrability asserted.

Uses: Lemma 8.20, Lemma 8.19, Lemma 8.17, Lemma 8.18, Proposition 8.11. Not vacuous: as for `QD.Orbitalbounds.Stmt`.
Words of the proof: `h = (τ + η)^{-1/2}`; the maximum in (7.15) decreases at most like `h^{-1/4}`; constants in (7.16). -/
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
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let Fams : Set (Option (ℕ × ℝ)) := {F | F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')}
    let γf : Option (ℕ × ℝ) → ℝ → ℕ → ℝ := fun F t => match F with
      | none => if cont then M3.familyDenominators (hdf t) else M3.jumpDenominators L (htf t) qstar
      | some F' => M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf t) hJ)
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    ∀ t₁ t₂ : ℝ, sIn ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
      Real.log (hf t₂) - Real.log (hf t₁) = ∫ t in t₁..t₂, hf t ^ 2 / 2 ∧
      (cont = false → Real.log (htf t₂) - Real.log (htf t₁) = ∫ t in t₁..t₂, htf t ^ 2 / 2) ∧
      (cont = true → ∀ F ∈ Fams, ∀ C' : ℝ, 1 ≤ C' →
        (IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ ∧ ∫ t in t₁..t₂, 3 / 8 * hf t ^ 2 ≤ Real.log (M3.familyLength C' M3.baseLengthExp J (hf t₂) hJ) - Real.log (M3.familyLength C' M3.baseLengthExp J (hf t₁) hJ)) ∧
        (IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ ∧ ∫ t in t₁..t₂, 3 / 8 * hf t ^ 2 ≤ Real.log (M3.familyLength C' M3.furtherLengthExp J (hf t₂) hJ) - Real.log (M3.familyLength C' M3.furtherLengthExp J (hf t₁) hJ))) ∧
      ∀ F ∈ Fams, ∀ j : ℕ, (∀ t, sIn ≤ t → t ≤ sFin → 0 < γf F t j) ∧
        (IntervalIntegrable (fun t => 3 / 8 * (j : ℝ) * htf t ^ 2) volume t₁ t₂ ∧ ∫ t in t₁..t₂, 3 / 8 * (j : ℝ) * htf t ^ 2 ≤ Real.log (γf F t₂ j) - Real.log (γf F t₁ j))

end QD.M4RatesClaim
