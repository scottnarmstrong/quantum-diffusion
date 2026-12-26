module

public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Lemma 7.7: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Noise

/-- **Lemma 7.7** (standing assumptions §7.1; proof Lemma 7.7).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt`; the pair as in `QD.M3Products.Stmt` (upper parameters
`w₁, w₂` with common `η`, signs `up₁, up₂`, upper first for opposite signs, trace fields `gf w` on the branch of Proposition 5.1).
`R = L^{ν₀}` with `L ≥ L₀` (standing ); `C, L₀` depend on `I, c_*` (standing convention ). The variant with a
numerical constant and any `L ≥ 2`, `R ≥ 1` (§7.3) is the claim `QD.M3NoisealtClaim`.

Clause map (paper clause; Lean form; difference and reason):
* "the hypotheses of Lemma 7.6": block, trace and `X⁺` bounds at both underlying upper parameters.
* "`‖𝓘‖ ≤ 2` at both parameters": `IsUnit (1 - τX⁺⁺(w)S) ∧ ‖traceSolve S s G_w‖ ≤ 2` for `w ∈ {w₁, w₂}` (the invertibility is
  part of the meaning of `𝓘`; Lean's inverse is junk otherwise). At a lower parameter `𝓘` is conjugated (§7.2), same norm.
* "(7.1)" (`0 < υ ≤ 1`): `QD.M3.FourthPowerHyp υ h G_w` at both upper parameters (both orientations are inside the
  definition, so the lower parameters are covered).
* "For every subset of directions": `∀ D : Finset (CubeDirection Λ M)`; `X'_ι = QD.pairNoise S s G₁ G₂ ι`.
* (7.26): `∑_{ι∈D} (‖X'_ι f‖₂² + ‖(X'_ι)ᵗ f‖₂²) ≤ CR^{12}υh⁶‖f‖₂²` for every `f`.
* (7.27): for `‖f‖_∞ ≤ 1` and every `x`, `∑_{ι∈D}(|(X'_ι f)_x|² + |((X'_ι)ᵗ f)_x|²) ≤ CR^{12}υh⁶`.
* "For the test of (7.22) the sum of the two squared Euclidean norms over the directions is at most `CR⁸υh⁴(b_f + 𝖰_f)`": for a
  conjugate pair (`w₁ = w₂`, `up₁ = true`, `up₂ = false`) and `f = 𝟙_𝒜`, with `b_f = QD.M3.boxMass X⁺ f`,
  `𝖰_f = QD.M3.boxQ h X⁺ f`.

Uses: Lemma 7.9 (noise of `𝖰_f`), Proposition 7.1 (bracket of the increments of `X`), proof of Lemma 13.9 ((7.27)
"for each row"), proof of Lemma 13.10 (box estimates "in either orientation"), Lemma 18.5.

Not vacuous: as for `QD.M3Products.Stmt`; at `G = msc(w) Id` and `υ = 1`, (7.1) holds for `h ≥ 1`, and `‖𝓘‖ ≤ 2` holds for
`ε₂`-close data ((6.17)).

Words of the paper's proof: cyclicity of the trace; covariance and trace bracket (6.2), (6.20) giving
(7.28); `‖𝓘‖ + τ‖X⁺‖ ≤ 6`; seven shifts (7.29); split at `‖G_{yx}‖²_{2,M} ≤ υ`; (7.1) in both
orientations; Schur's test against `u_f`; (7.25); `‖u_f‖₂² ≤ 2h²𝖰_f`; (7.24). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) →
  ∀ gf : ℂ → Λ → ℂ,
  ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
    let S := walkMatrix c Λ
    let w₁ : ℂ := ⟨E₁, η⟩
    let w₂ : ℂ := ⟨E₂, η⟩
    (∀ w ∈ ({w₁, w₂} : Set ℂ), M4.IsStabilityBranch H' S s w (gf w)) →
    let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun w => shiftedResolvent H' S s w (gf w)
    let Xp : ℂ → Matrix Λ Λ ℂ := fun w => twoRes (Gf w) (Gf w)ᴴ
    let G₁ := if up₁ then Gf w₁ else (Gf w₁)ᴴ
    let G₂ := if up₂ then Gf w₂ else (Gf w₂)ᴴ
    let h : ℝ := heightLength (1 - s) η
    let R := M3.lengthR L ν₀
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

end QD.M3Noise
