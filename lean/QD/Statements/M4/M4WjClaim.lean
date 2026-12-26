module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4WjClaim`: the exact statement

Source: §8.5.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4WjClaim

/-- **Claim `M4WjClaim`**, §8.5 (`w_j`).

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "for every multi-index `j` of order at most the largest tested order, `w_j = 24(1 + C_w)(h̃²)^{1-ϑ_j}(h²)^{ϑ_j}`"
(`QD.M4.weightBound`), "so that `∑ₓ(S Im g_{s₀})ₓγ_{|j|}⁻²|(x - y)^j|²(X⁺_s)ₓᵧ ≤ w_j Im g_{s₀,y}`, and the same with `(X⁺_s)ᵧₓ`, for every
site `y`, by (8.21); at the tested orders this is the column test averaged over a basis. By (8.19) the same sums are also at
most `6R²h² Im g_{s₀,y}`": hypotheses those of Lemma 8.14 (basic, tests, a case with `C_w`), `L ≥ L₀` (as Proposition 8.8);
`|j| ≤ topOf F`; both orders `rev`.

Uses: Lemma 8.19, Lemma 8.18. Not vacuous: as for `QD.Orbitalbounds.Stmt`.
Words of the proof: (8.21); the column test averaged over a basis; (8.19); `M⁻¹∑_o U(e_{y,o}) = Im g_{s₀,y}`. -/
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
    let W := M4.weightField S g₀
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    ∀ Cw : ℝ, basic → tests → (if cont then M4.SharpCaseCont s η J Cd Cw n S g₀ else Cw = 0) →
    ∀ F ∈ Fams, ∀ j : Fin 3 → ℕ, multiIndexAbs j ≤ topOf F → ∀ y : Λ,
      let wsum : Bool → ℝ := fun rev => ∑ x, W x * ((displacementMonomial j (x.1 - y.1) : ℝ) ^ 2 / γf F s (multiIndexAbs j) ^ 2) *
        (if rev then twoRes G Gᴴ y x else twoRes G Gᴴ x y).re
      ∀ rev : Bool, wsum rev ≤ M4.weightBound Cw ht h (ordOf F) j * (g₀ y).im ∧ wsum rev ≤ 6 * R ^ 2 * h ^ 2 * (g₀ y).im

end QD.M4WjClaim
