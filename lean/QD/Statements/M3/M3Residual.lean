module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Lemma 7.8: the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Residual

/-- **Lemma 7.8** (`X_res` at §7.3; standing assumptions §7.1;
proof Lemma 7.8).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt`; the pair as in `QD.M3Products.Stmt`. Constants: `CV, C, L₀, ε₂₀`
depend on `I = [a, b]` and `c_*` (`∃ CV C L₀ ε₂₀` after `∀ cstar`).

The constant `C_V` depends only on `I` and `c_*` (§7.3): `∃ CV` stands after `∀ cstar`, in the block `∃ CV C L₀ ε₂₀`. The
box-estimate conjunct for Lemma 7.7 makes Lemma 7.7 an input of this statement
(`CV := max(C_res, C_noise)`, from `QD.M3Noise.Stmt`).

Clause map (paper clause; Lean form; difference and reason):
* "Under (7.1) and (7.2) at both parameters": `QD.M3.FourthPowerHyp υ h G_w` and `QD.M3.DataBounds … G_w (gf w)`
  for `w ∈ {w₁, w₂}`, `0 < υ ≤ 1`.
* "for every set `𝒮` of roots": `X_res = QD.M3.residualDrift S s G₁ G₂ 𝒮`.
* (7.30), `‖X_res‖ + ‖X_res‖_{∞→∞} + ‖X_resᵗ‖_{∞→∞} ≤ CR^{1000}υh⁴`: for all `x, y`,
  `‖X_res‖ + ∑_{y'} |X_res(x, y')| + ∑_{x'} |X_res(x', y)| ≤ CR^{1000}υh⁴` (equivalent to the sum of the two maxima).
* (7.31), "for the test of (7.22)" (conjugate pair, `f = 𝟙_𝒜`):
  `‖X_res f‖₂ + ‖X_resᵗ f‖₂ ≤ C_V R^{154} υ h³ √(b_f + 𝖰_f)`.
* "`C_V` … may also be used for the box estimate of Lemma 7.7": the box estimate of `QD.M3Noise.Stmt` with `C_V`, for
  every subset of directions (input Lemma 7.7).
* `IsUnit (1 - τX⁺⁺(w)S)` at both parameters (`X_res` reads `𝓘` through the noise coefficients and `Υ`).

Uses: Proposition 7.1 (drift of `X`), Lemma 7.9 (both box bounds with `C_V`), proof of Lemma 13.9 ((7.30) row
estimates), proof of Lemma 13.10 (box estimates "in either orientation"), Lemma 18.5.

Not vacuous: as for `QD.M3Noise.Stmt`; `DataBounds` is exhibited in `QD/Defs/M3/Examples.lean`.

Words of the paper's proof: test against a unit site vector; single drifts by `‖Υ‖` ((7.17) at order zero) and
(7.23), (7.25); the cross term (7.32) at each shift with `k_{xy}`, covariance at the roots, duality,
both square sums of (7.10), Schur's test; two diagonal factors by Cauchy–Schwarz in `ι`; row sums with
`∑_ι V_ι GG^* V_ι ⪯ diag(S⟨GG^*⟩) ⪯ R⁴h² Id`. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ CV C L₀ ε₂₀ : ℝ, 0 < CV ∧ 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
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
    let mf : ℂ → ℂ := fun w => if 0 < η then scStieltjes w else mscBoundary w.re
    let G₁ := if up₁ then Gf w₁ else (Gf w₁)ᴴ
    let G₂ := if up₂ then Gf w₂ else (Gf w₂)ᴴ
    let h : ℝ := heightLength (1 - s) η
    let R := M3.lengthR L ν₀
    (∀ w ∈ ({w₁, w₂} : Set ℂ),
      M3.FourthPowerHyp υ h (Gf w) ∧ M3.DataBounds S s η (mf w) n L R ε₂ (Gf w) (gf w)) →
    (∀ w ∈ ({w₁, w₂} : Set ℂ), IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (Gf w) (Gf w) * cplx S))) ∧
    (∀ 𝒮 : Finset (Root Λ),
      let Xres := M3.residualDrift S s G₁ G₂ 𝒮
      ∀ x y : Λ, matOpNorm Xres + ∑ y', ‖Xres x y'‖ + ∑ x', ‖Xres x' y‖ ≤ C * R ^ 1000 * υ * h ^ 4) ∧
    (w₁ = w₂ → up₁ = true → up₂ = false → ∀ 𝒜 : Finset (Fin 3 → ℤ),
      let f : Λ → ℂ := indicator 𝒜
      let bQ := M3.boxMass (Xp w₁) f + M3.boxQ h (Xp w₁) f
      (∀ 𝒮 : Finset (Root Λ),
        let Xres := M3.residualDrift S s G₁ G₂ 𝒮
        √(M3.euclidNormSq (Xres *ᵥ f)) + √(M3.euclidNormSq (Xresᵀ *ᵥ f)) ≤ CV * R ^ 154 * υ * h ^ 3 * √bQ) ∧
      ∀ D : Finset (CubeDirection Λ M),
        ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) + M3.euclidNormSq ((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f)) ≤
          CV * R ^ 8 * υ * h ^ 4 * bQ)

end QD.M3Residual
