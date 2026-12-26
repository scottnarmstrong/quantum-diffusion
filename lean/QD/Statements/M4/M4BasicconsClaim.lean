module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Claim `M4BasicconsClaim`: the exact statement

Source: §8.1.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4BasicconsClaim

/-- **Claim `M4BasicconsClaim`**, §8.1 ("Since `S` is stochastic, the basic bounds give `R⁻¹ ≤ Im g_{s₀,x} ≤ R`,
the same bounds for `(S Im g_{s₀})ₓ` and `U(ψ)`, and `|Im gₓ - Im g_{s₀,x}| ≤ Im g_{s₀,x}/(10R)`").

Pointwise setting of §8 as in `QD.Orbitalbounds.Stmt` (Definition 8.1, Definition 8.2, Definition 8.4, written out).

Clause map: hypothesis (8.3) (`QD.M4.BasicBounds` only); conclusions for every site `x` and unit vector `ψ` at `x`:
`R⁻¹ ≤ Im g_{s₀,x} ≤ R`, `R⁻¹ ≤ (S Im g_{s₀})ₓ ≤ R`, `R⁻¹ ≤ U(ψ) ≤ R`, `|Im gₓ - Im g_{s₀,x}| ≤ Im g_{s₀,x}/(10R)`. Here `g₀`, `g` are the
trace fields on the branch (`gₓ = ⟨Gₓₓ⟩`, `QD.SolvesShifted`).

Uses: Lemma 8.19, Lemma 8.13, Lemma 8.17, Lemma 8.15, Lemma 8.12, Proposition 8.8, and (8.14).
Not vacuous: (8.3) holds at `G = G₀ = m_sc Id`, `R ≥ 2`. Words of the proof: `S` stochastic; normalized trace of the block bounds. -/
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
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent H' S s z g
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let h := hf s
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    let W := M4.weightField S g₀
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    M4.BasicBounds n L R h G₀ G →
    ∀ x : Λ, R⁻¹ ≤ (g₀ x).im ∧ (g₀ x).im ≤ R ∧ R⁻¹ ≤ W x ∧ W x ≤ R ∧
      (∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → R⁻¹ ≤ U x ψ ∧ U x ψ ≤ R) ∧
      |(g x).im - (g₀ x).im| ≤ (g₀ x).im / (10 * R)

end QD.M4BasicconsClaim
