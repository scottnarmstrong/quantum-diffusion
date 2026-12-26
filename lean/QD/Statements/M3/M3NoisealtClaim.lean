module

public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Claim `M3NoisealtClaim`: the exact statement

Source: §7.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3NoisealtClaim

/-- **Claim `M3NoisealtClaim`**, §7.3: "The noise estimate uses only the Euclidean bound on the inverse in
(7.7). When this is given directly, we may take any `L ≥ 2` and `R ≥ 1` in the next lemma, without restrictions on `h` or
`log(n+M)` beyond `τ + η > 0`. Its constant is numerical."

Clause map (paper clause; Lean form; difference and reason):
* "Its constant is numerical": `∃ C` first, before `c_*`, `I` and everything else.
* "any `L ≥ 2` and `R ≥ 1`": `∀ R ≥ 1` (`L` enters only through `R`, so it is not a parameter here); no hypothesis on `h` or on
  `log(n+M)`; `τ + η > 0` is part of the branch hypothesis (`QD.M4.IsStabilityBranch`: `η > 0` or the positive branch, `s < 1`).
* "the Euclidean bound on the inverse … given directly": `IsUnit (1 - τX⁺⁺S) ∧ ‖𝓘‖ ≤ 2` at both parameters, as in
  `QD.M3Noise.Stmt`.
* conclusions: those of `QD.M3Noise.Stmt` ((7.26), (7.27), the box estimate), with the numerical `C`.
  The standing setting (`c_*`, (C3), `E_i ∈ I`, cube, `M ≥ 1`, Hermitian input) is kept: it is the setting of "the next lemma".

Uses: Lemma 7.9 (the noise of `𝖰_f` for arbitrary `L ≥ 2`, `ν₀ > 0`, via `M3BoxaltClaim`), proof of Lemma 13.10.

Not vacuous: as for `QD.M3Noise.Stmt`.

Words of the paper's proof: the proof of Lemma 7.7 uses (7.7) only through `‖𝓘‖ + τ‖X⁺‖ ≤ 6`. -/
def Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) →
  ∀ gf : ℂ → Λ → ℂ,
  ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
  ∀ R : ℝ, 1 ≤ R →
    let S := walkMatrix c Λ
    let w₁ : ℂ := ⟨E₁, η⟩
    let w₂ : ℂ := ⟨E₂, η⟩
    (∀ w ∈ ({w₁, w₂} : Set ℂ), M4.IsStabilityBranch H' S s w (gf w)) →
    let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun w => shiftedResolvent H' S s w (gf w)
    let Xp : ℂ → Matrix Λ Λ ℂ := fun w => twoRes (Gf w) (Gf w)ᴴ
    let G₁ := if up₁ then Gf w₁ else (Gf w₁)ᴴ
    let G₂ := if up₂ then Gf w₂ else (Gf w₂)ᴴ
    let h : ℝ := heightLength (1 - s) η
    (∀ w ∈ ({w₁, w₂} : Set ℂ), (∀ x y, matOpNorm (block (Gf w) x y) ≤ R ^ 2) ∧
      (∀ x, (R ^ 2)⁻¹ ≤ (gf w x).im ∧ (gf w x).im ≤ R ^ 2) ∧ matOpNorm (Xp w) ≤ 4 * h ^ 2 ∧
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gf w) (Gf w) * cplx S)) ∧ matOpNorm (traceSolve S s (Gf w)) ≤ 2 ∧
      M3.FourthPowerHyp υ h (Gf w)) →
    let X' : CubeDirection Λ M → Matrix Λ Λ ℂ := pairNoise S s G₁ G₂
    ∀ D : Finset (CubeDirection Λ M),
      (∀ f : Λ → ℂ, ∑ ι ∈ D, (M3.euclidNormSq (X' ι *ᵥ f) + M3.euclidNormSq ((X' ι)ᵀ *ᵥ f)) ≤
        C * R ^ 12 * υ * h ^ 6 * M3.euclidNormSq f) ∧
      (∀ f : Λ → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ x : Λ,
        ∑ ι ∈ D, (‖(X' ι *ᵥ f) x‖ ^ 2 + ‖((X' ι)ᵀ *ᵥ f) x‖ ^ 2) ≤ C * R ^ 12 * υ * h ^ 6) ∧
      (w₁ = w₂ → up₁ = true → up₂ = false → ∀ 𝒜 : Finset (Fin 3 → ℤ),
        let f : Λ → ℂ := indicator 𝒜
        ∑ ι ∈ D, (M3.euclidNormSq (X' ι *ᵥ f) + M3.euclidNormSq ((X' ι)ᵀ *ᵥ f)) ≤
          C * R ^ 8 * υ * h ^ 4 * (M3.boxMass (Xp w₁) f + M3.boxQ h (Xp w₁) f))

end QD.M3NoisealtClaim
