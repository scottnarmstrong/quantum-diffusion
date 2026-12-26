module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Data

/-!
# Claim `M4DriftClaim`: the exact statement

Source: §8.3.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M4DriftClaim

/-- **Claim `M4DriftClaim`**, §8.3 ((8.12)).

Clause map (paper clause; Lean form):
* "hold at a time at which (8.3) and (8.9) hold, with `ε₂` smaller and `L` larger than constants depending only on `I` and
  `c_*`": `QD.M4.BasicBounds` and the four bounds of (8.9) written out (`‖G_{xy}‖ ≤ R²`, `R⁻² ≤ Im gₓ ≤ R²`,
  `‖X⁺‖ ≤ 4h²`, `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`; not `QD.M4.EvolutionCore`, whose `h ≤ n` and `‖X⁺ - K⁺‖ ≤ ε₂h²` follow the display (8.9)
  in Definition 8.9, and are not assumed here) with `ε₂ ≤ ε₂₀`, `L ≥ L₀`; the setting at `s` (initial `G₀` at `s₀`).
* "Let the denominators satisfy `γ₀ = 1` and `γ₁ ≥ h`, and let the coefficients of (6.13) sum to at most `C_q` for every `k` of
  order at most the largest tested order; let `𝖿 ≥ 1` and `υ𝖿 ≤ 1`. If, in both orientations, `‖p‖₂ ≤ υh` …, and
  `‖G^{(k)}‖ ≤ C_qR⁴𝖿h²` and `‖PₓG^{(k)}‖ + ‖G^{(k)}Pₓ‖ ≤ C_qR⁴h`": `QD.M3.DisplacedHyp Cq R f υ h γ qmax G` and
  `QD.M3.FourthPowerHyp υ h G`, `0 < υ ≤ 1`, largest order `q_max`.
* conclusions "for these `k` and all sites": `‖Υ‖ ≤ CR^{150}υ`, `‖𝒲^{(k)}‖ ≤ C_qR^{200}υ𝖿²h⁴`,
  `‖𝒲^{(k)}Pₓ‖ + ‖Pₓ𝒲^{(k)}‖ ≤ C_qR^{200}υ𝖿h³`, `‖𝒲^{(k)}_{xy}‖ ≤ C_qR^{200}υh²`, with `Υ`, `𝒲` over all roots
  (`QD.M3.upsilonOn`, `QD.M3.resolventDriftOn` with `Finset.univ`), in both orientations; `C_q` of the conclusion is a function of
  the `C_q` of the hypothesis (`∀ Cq ∃ Cq'`). the invertibility (so that `Υ` is not a junk value).

Uses: Lemma 13.10, Lemma 8.20, Lemma 8.19, Lemma 11.4, Lemma 8.17, Lemma 18.5, Lemma 8.18, Proposition 13.2.
Not vacuous: as `QD.M3Drift.Stmt`. Words of the proof: Lemma 7.5; (8.3) and (8.9) give (7.2). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ Cq : ℝ, 0 < Cq → ∃ Cq' : ℝ, 0 < Cq' ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s₀ s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ s → s ≤ 1 → (η = 0 → s < 1) →
  ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent H' S s z g
    let h : ℝ := heightLength (1 - s) η
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let R := M3.lengthR L ν₀
    M4.BasicBounds n L R h G₀ G →
    -- (8.9) (without the further conditions `h ≤ n`, `‖X⁺ - K⁺‖ ≤ ε₂h²` of Definition 8.9)
    (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) → (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) →
    matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2 → matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * h ^ 2 →
    ∀ (f : ℝ) (γ : ℕ → ℝ) (qmax : ℕ), M3.DisplacedHyp Cq R f υ h γ qmax G → M3.FourthPowerHyp υ h G →
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S)) ∧
      matOpNorm (M3.upsilonOn S s G' Finset.univ) ≤ C * R ^ 150 * υ ∧
      ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qmax →
        let 𝒲k := orbDisplaceNorm γ k (M3.resolventDriftOn S s G' Finset.univ)
        matOpNorm 𝒲k ≤ Cq' * R ^ 200 * υ * f ^ 2 * h ^ 4 ∧
        (∀ x, matOpNorm (𝒲k * siteProj M x) + matOpNorm (siteProj M x * 𝒲k) ≤ Cq' * R ^ 200 * υ * f * h ^ 3) ∧
        ∀ x y, matOpNorm (block 𝒲k x y) ≤ Cq' * R ^ 200 * υ * h ^ 2

end QD.M4DriftClaim
