module

public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Displacement
public import QD.Defs.Setting.Inputs

/-!
# Lemma 7.11: the exact statement

Notation
§7.6, proof Lemma 7.11.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Separated

/-- **Lemma 7.11** ((7.43) at §7.6; standing assumptions
§7.1; proof Lemma 7.11).

Setting: `c_*`, (C3), `I = [a, b]`, a cube `Λ` of side `n`, `S = walkMatrix c Λ`, a time `s ∈ [0, 1]` and `z = E + iη` with
`E ∈ I`, `0 ≤ η ≤ 1`, `τ + η > 0`; `h = (τ + η)^{-1/2}`; `K⁺_s = walkKernel S s m m̄` with `m = msc(z)`. `C` depends on
`I, c_*` (standing).

Clause map (paper clause; Lean form; difference and reason):
* "`h ≤ n`, `‖X⁺‖ ≤ 4h²` and `max_i 𝗆_i(s) ≤ 1`" with `𝗆_i = h^{-202}‖(X⁺ - K⁺_s)^{[200eᵢ]}‖` ((7.43),
  `QD.displacementError τ η i X⁺ K⁺_s`): the same hypotheses for an arbitrary site matrix `X` in place of `X⁺`. Difference: the
  lemma is stated for every matrix with these bounds, which is stronger. Reason: "It requires no information about the evolution"
  (§7.6); the proof reads `X⁺` only through these bounds (and `K⁺_s` is symmetric, so the transpose has the same `𝗆_i`).
* "every two coordinate boxes `Λ', Λ'' ⊂ Λ`, with distance in `ℓ^∞`": `IsBox Λ'`, `IsBox Λ''`, `Λ', Λ'' ⊆ Λ`; the distance is
  written as: for every `d ≥ 0` with `d ≤ supDist x y` for all `x ∈ Λ'`, `y ∈ Λ''` (the minimum is attained and the bound decreases
  in `d`, so this is equivalent).
* (7.44): `‖𝟙_{Λ'}X𝟙_{Λ''}‖ + ‖𝟙_{Λ'}Xᵗ𝟙_{Λ''}‖ ≤ Ch²(1 + d/h)^{-200}` (`𝟙_{Λ'} = diagonal (indicator Λ')`).
* (7.45), `‖(K⁺_s)^{[jeᵢ]}‖ ≤ C_j h^{j+2}` for `0 ≤ j ≤ 200`, in the form needed by Lemma 7.12 and Proposition 11.1:
  "For `h ≤ C₀n` the same argument applies with constants depending also on `C₀` in (7.45)" (proof of Lemma 7.11): `∀ C₀ ≥ 1 ∃ C₁`
  with `h ≤ C₀n`.

Uses: `M4SeparatedClaim` (§8.3, the column estimates), Lemma 8.19, Lemma 13.9, Lemma 7.12 (walk moments),
Lemma 11.4 / Proposition 11.7 (multiplier bounds by shell summation).

Not vacuous: `X = K⁺_s` has `𝗆_i = 0` and `‖K⁺_s‖ ≤ h² ≤ 4h²`.

Words of the paper's proof: the norm bound at distance `≤ h`; a coordinate `i` realizing the distance; the walk estimates of
Lemma 5.5 and Schur's test; `‖(X⁺)^{[200eᵢ]}‖ ≤ Ch^{202}`; the one-coordinate displacement estimate (6.15). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C : ℝ, 0 < C ∧
  (∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
      let S := walkMatrix c Λ
      let z : ℂ := ⟨E, η⟩
      let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
      let K := walkKernel S s m (starRingEnd ℂ m)
      let h := heightLength (1 - s) η
      ∀ X : Matrix Λ Λ ℂ, h ≤ n → matOpNorm X ≤ 4 * h ^ 2 → (∀ i, displacementError (1 - s) η i X K ≤ 1) →
      ∀ Λ' Λ'' : Finset (Fin 3 → ℤ), IsBox Λ' → IsBox Λ'' → Λ' ⊆ Λ → Λ'' ⊆ Λ →
      ∀ d : ℝ, 0 ≤ d → (∀ x ∈ Λ', ∀ y ∈ Λ'', d ≤ supDist x y) →
        let P' : Matrix Λ Λ ℂ := Matrix.diagonal (indicator Λ')
        let P'' : Matrix Λ Λ ℂ := Matrix.diagonal (indicator Λ'')
        matOpNorm (P' * X * P'') + matOpNorm (P' * Xᵀ * P'') ≤ C * h ^ 2 * (1 + d / h) ^ (-200 : ℤ)) ∧
  -- (7.45) for `h ≤ C₀ n`
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C₁ : ℝ, 0 < C₁ ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → 0 < (1 - s) + η →
      let S := walkMatrix c Λ
      let z : ℂ := ⟨E, η⟩
      let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
      let h := heightLength (1 - s) η
      h ≤ C₀ * n → ∀ (i : Fin 3) (j : ℕ), j ≤ 200 →
        matOpNorm (siteDisplace (Pi.single i j) (walkKernel S s m (starRingEnd ℂ m))) ≤ C₁ * h ^ (j + 2)

end QD.M3Separated
