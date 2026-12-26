module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4RankClaim`: the exact statement

Source: §8.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4RankClaim

/-- **Claim `M4RankClaim`**, §8.1 ((8.6)).

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: "At every time with `h ≥ L/2` and for large `L`, every `Λ' ∈ 𝒦(h₀)` satisfies `(M|Λ'|)^{1/(2q_pol)} ≤ 𝖿^{1/20}`": `∃ L₀`
(after `I, c_*` only; the paper names no dependence), `L/2 ≤ h`, `Λ' ∈ 𝒦` of the doubling interval containing `s`; `q_pol = 10⁹` for
the continuation (system condition).

Uses: Lemma 13.4, Lemma 11.2, Lemma 8.15, Lemma 8.18, Proposition 13.2. Not vacuous: as for `QD.Orbitalbounds.Stmt`.
Words of the proof: `M ≤ R ≤ h₀`, `|Λ'| ≤ (2h₀⁴)³`, `𝖿 ≥ h₀^{10⁻⁴}`; with jumps the choice of `q_pol`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ),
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
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let h := hf s
    let ff : ℝ → ℝ := fun t => if cont then M4.fCont (hf t) else M4.fJump L
    let fF := ff s
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    let h₀ := M4.doublingStart (hf sIn) (hf sFin) h
    let 𝒦 : Set (Finset (Fin 3 → ℤ)) := if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ}
    L / 2 ≤ h → ∀ Λ' ∈ 𝒦, ((M : ℝ) * Λ'.card) ^ (1 / (2 * (qpol : ℝ))) ≤ fF ^ (1 / 20 : ℝ)

end QD.M4RankClaim
