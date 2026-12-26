module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Data

/-!
# Claim `M4SeparatedClaim`: the exact statement

Source: §8.3.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4SeparatedClaim

/-- **Claim `M4SeparatedClaim`**, §8.3 ((8.13)).

Clause map: "If `h ≤ n`, `‖X⁺_s‖ ≤ 4h²` and (8.10) holds, then for all coordinate boxes `Λ', Λ'' ⊂ Λ`, with `dist` the `ℓ^∞` distance,
`‖𝟙_{Λ'}X⁺_s𝟙_{Λ''}‖ + ‖𝟙_{Λ'}(X⁺_s)ᵗ𝟙_{Λ''}‖ ≤ Ch²(1 + dist(Λ', Λ'')/h)^{-200}`": `X⁺_s = 𝒳(G, G^*)` at a resolvent on the branch,
(8.10) = `QD.M4.MomentHyp`; the distance is written as every lower bound `d ≥ 0` of the `ℓ^∞` distances (equivalent, the box pair
is nonempty or the left side is zero); `C` depends on `I, c_*`.

Uses: Lemma 13.9, Lemma 8.19 (Step 2). Not vacuous: at `X = K⁺` the hypotheses hold (walk moments).
Words of the proof: Lemma 7.11. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
  ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), H'.IsHermitian →
    M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let h := heightLength (1 - s) η
    let G := shiftedResolvent H' S s z g
    let X := twoRes G Gᴴ
    h ≤ n → matOpNorm X ≤ 4 * h ^ 2 → M4.MomentHyp S s η m G →
    ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ →
    ∀ d : ℝ, 0 ≤ d → (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
      let P' : Matrix Λ Λ ℂ := Matrix.diagonal (indicator Λ')
      let P'' : Matrix Λ Λ ℂ := Matrix.diagonal (indicator Λ'')
      matOpNorm (P' * X * P'') + matOpNorm (P' * Xᵀ * P'') ≤ C * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)

end QD.M4SeparatedClaim
