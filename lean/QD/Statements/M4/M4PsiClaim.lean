module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4PsiClaim`: the exact statement

Source: §8.5.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4PsiClaim

/-- **Claim `M4PsiClaim`**, §8.5 ((8.28), (8.29)).

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "`Ψ(k₁, k₂, k₃) ≤ γ_{|k₂|}⁻²w_{k₁}w_{k₃}U(ψ)`, and the same with `6R²h²` in place of either `w`": `QD.M4.psiTerm` (with
`X⁺_s = 𝒳(G, G^*)` and the column weights of `G`, as defined), for every family, both orientations, site `x₀`, unit vector `ψ`, and
`k₁, k₃` of order at most the largest tested order (`k₂` arbitrary: `|y - y'|_∞ ≤ 1` on the support of `S`); hypotheses those of
`M4WjClaim`. Both orientations (§8.1, "in the reverse orientation the transpose of `X⁺_s` also replaces `X⁺_s`, while `g_{s₀}` and
`U(ψ)` do not change"): `G' ∈ {G, G^*}`; `QD.M4.psiTerm S g₀ G^*` reads `𝒳(G^*, G) = (X⁺_s)ᵗ` and the column weights of `G^*`, which is
the reverse orientation (Lemma 8.19 is stated for both).

Uses: Lemma 8.19 (Step 1). Not vacuous: as for `QD.Orbitalbounds.Stmt`.
Words of the proof: summing over `x` first (`M4WjClaim` at `y`), `∑_y Im g_{s₀,y}S_{yy'} = (S Im g_{s₀})_{y'}`, `|y - y'|_∞ ≤ 1`, the
weighted column bound at `x₀`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ), ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L →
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
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent H' S s z g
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
    let topOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => if cont then qstar else qmax
      | some F' => F'.1
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    ∀ Cw : ℝ, basic → tests → (if cont then M4.SharpCaseCont s η J Cd Cw n S g₀ else Cw = 0) →
    ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
    ∀ k₁ k₂ k₃ : Fin 3 → ℕ, multiIndexAbs k₁ ≤ topOf F → multiIndexAbs k₃ ≤ topOf F →
      let Ψ := M4.psiTerm S g₀ G' x₀ ψ (γf F s) k₁ k₂ k₃
      let w : (Fin 3 → ℕ) → ℝ := M4.weightBound Cw ht h (ordOf F)
      let γ2 := (γf F s (multiIndexAbs k₂) ^ 2)⁻¹
      Ψ ≤ γ2 * w k₁ * w k₃ * U x₀ ψ ∧ Ψ ≤ γ2 * (6 * R ^ 2 * h ^ 2) * w k₃ * U x₀ ψ ∧
        Ψ ≤ γ2 * w k₁ * (6 * R ^ 2 * h ^ 2) * U x₀ ψ

end QD.M4PsiClaim
