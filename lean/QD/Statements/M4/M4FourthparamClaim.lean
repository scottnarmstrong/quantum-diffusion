module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4FourthparamClaim`: the exact statement

Source: §8.4.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4FourthparamClaim

/-- **Claim `M4FourthparamClaim`**, §8.4 ((8.14)).

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "Under (8.3), `R⁻¹ ≤ U(ψ) ≤ R`, so in both systems `𝗐^{1/2} ≤ υh ≤ R³𝗐^{1/2}`": for every site and unit vector,
`𝗐 = 𝗐(U(ψ))`. "and `υ ≤ 𝖻` for large `L`": `∃ L₀` after `q_pol, q_*, C_d` and the orders (`C_d` enters the continuation bound);
"`υ/𝖻 = L^{-0.03}` with jumps, and `υ/𝖻 ≤ R²C_d^{1/2}J^{10⁻⁸/2-10⁻⁴}` for the continuation".

Uses: Lemma 8.20, Lemma 8.19, Lemma 8.13, Lemma 8.17, Proposition 8.8. Not vacuous: as for `QD.Orbitalbounds.Stmt`.
Words of the proof: `M4BasicconsClaim`; `h_d ≤ C_dJ^{10⁻⁸}h` (`h ≥ h(s_J)`). -/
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
    let h := hf s
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    let hd := hdf s
    let wf : ℝ → ℝ → ℝ := fun t U => if cont then M4.wCont (hdf t) U else M4.wJump L (hf t)
    let bf : ℝ → ℝ := fun t => if cont then M4.bCont J (hf t) else M4.bJump L
    let bb := bf s
    let υ := if cont then M4.upsilonCont R hd h else M4.upsilonJump L
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    M4.BasicBounds n L R h G₀ G →
    (∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      √(wf s (U x₀ ψ)) ≤ υ * h ∧ υ * h ≤ R ^ 3 * √(wf s (U x₀ ψ))) ∧
    υ ≤ bb ∧ (cont = false → υ / bb = L ^ (-(3 / 100 : ℝ))) ∧
    (cont = true → υ / bb ≤ R ^ 2 * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ))

end QD.M4FourthparamClaim
