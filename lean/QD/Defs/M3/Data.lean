module

public import QD.Defs.M3.Columns
public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Displacement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The size hypotheses of §7: (7.2), the increment size `b`, the displacement hypotheses (7.14)

Sources: §7.1 (the parameters and (7.2)) ((7.4)), §7.2
(the denominators, the split coefficients and (7.14)).

**Parameters.** At an upper parameter `z = E + iη` (`0 ≤ η ≤ 1`, `τ > 0` if `η = 0`) and time `s` (`τ = 1 - s`), the
length is `h = (τ + η)^{-1/2}` (`QD.heightLength`), `X⁺ = X_s(z, z̄) = 𝒳(G, G^*)`, `X⁺⁺ = X_s(z, z) = 𝒳(G, G)`,
`K⁺⁺ = K_s(z, z) = (msc(z)⁻² - sS)⁻¹` (`QD.walkKernel S s m m`). The semicircle value `m` is passed as an argument, as in the
definitions: `m = QD.scStieltjes z` for `η > 0`, `m = QD.mscBoundary E` for `η = 0`. `G` and `g` are the shifted resolvent and its
trace
field on the branch of Proposition 5.1 (statements assert `QD.M4.IsStabilityBranch`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M3

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds (7.2) at one upper parameter (§7.1): with `h = (τ + η)^{-1/2}`, `τ = 1 - s`, `n` the side length,
`log(n + M) ≤ R`, `h ≥ L/2`, `‖G_{xy}‖ ≤ R²` and `R⁻² ≤ Im gₓ ≤ R²` for all sites, `‖X⁺_s‖ ≤ 4h²`, `‖X⁺⁺_s - K⁺⁺_s‖ ≤ ε₂ h²`, where
`K⁺⁺_s = QD.walkKernel S s m m` for the semicircle value `m` at the parameter. -/
def DataBounds (S : Matrix σ σ ℝ) (s η : ℝ) (m : ℂ) (n : ℕ) (L R ε₂ : ℝ) (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (g : σ → ℂ) :
    Prop :=
  Real.log ((n : ℝ) + M) ≤ R ∧ L / 2 ≤ heightLength (1 - s) η ∧
    (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) ∧ (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) ∧
    matOpNorm (twoRes G Gᴴ) ≤ 4 * heightLength (1 - s) η ^ 2 ∧
    matOpNorm (twoRes G G - walkKernel S s m m) ≤ ε₂ * heightLength (1 - s) η ^ 2

/-- The size `b = C R^{2000} (√(w υ_*) + υ_*)` of the increments (§7.1, (7.4)), for `w ≥ 1`. -/
noncomputable def incrementBound (C R w υ : ℝ) : ℝ :=
  C * R ^ 2000 * (√(w * υ) + υ)

/-- The coefficients `c(k₁, k₂, k₃)` of the splits `k₁ + k₂ + k₃ = k` of (6.13) sum to at most `C_q` for every multi-index of
order `|k| ≤ q_max` (§7.2, "assume that the coefficients `c(k₁,k₂,k₃)` for the splits of each `k` sum to at most `C_q`").
The splits of `k` are enumerated as `k₁ ≤ k`, `k₂ ≤ k - k₁`, `k₃ = k - k₁ - k₂`. -/
def SplitSumBound (γ : ℕ → ℝ) (Cq : ℝ) (qmax : ℕ) : Prop :=
  ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qmax →
    ∑ k₁ ∈ Finset.Iic k, ∑ k₂ ∈ Finset.Iic (k - k₁), splitCoeff γ k₁ k₂ (k - k₁ - k₂) ≤ Cq

/-- The displacement hypotheses of §7 through the order `q_max` (§7.2): positive denominators with `γ₀ = 1`,
`γ₁ ≥ h` if `q_max ≥ 1`, split coefficients summing to at most `C_q`, `𝖿 ≥ 1`, and, in both orientations (`G` and `G^*`), for all
`|k| ≤ q_max` and every site `x`, (7.14): `‖G^{(k)}‖ ≤ C_q R⁴ 𝖿 h²`, `‖Pₓ G^{(k)}‖ + ‖G^{(k)} Pₓ‖ ≤ C_q R⁴ h`, and
`υ 𝖿 ≤ 1`. Here `G^{(k)} = γ_{|k|}⁻¹ G^{[k]}` is `QD.orbDisplaceNorm`. -/
def DisplacedHyp (Cq R f υ h : ℝ) (γ : ℕ → ℝ) (qmax : ℕ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  IsDenominatorSeq γ ∧ (1 ≤ qmax → h ≤ γ 1) ∧ SplitSumBound γ Cq qmax ∧ 1 ≤ f ∧ υ * f ≤ 1 ∧
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qmax →
      matOpNorm (orbDisplaceNorm γ k G') ≤ Cq * R ^ 4 * f * h ^ 2 ∧
      ∀ x : Λ, matOpNorm (siteProj M x * orbDisplaceNorm γ k G') + matOpNorm (orbDisplaceNorm γ k G' * siteProj M x) ≤
        Cq * R ^ 4 * h

end QD.M3
