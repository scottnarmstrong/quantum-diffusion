module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Localization

/-!
# Lemma 5.16: the exact statement

Proof §5.9.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M1Average

/-- **Lemma 5.16**.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`). Constants: "`C` depends also on `c₁`":
`∀ c_* c₁, ∃ C`, before `R`, the averages, `r` and the data.

Clause map (paper clause; Lean form; difference and reason):
* "Let `𝒬, 𝒬̃` have nonnegative entries vanishing at distance greater than `R ≥ 1`, with `𝒬𝟙 = 𝒬̃𝟙 = 𝟙`": complex site matrices
  with real nonnegative entries (`im = 0`, `0 ≤ re`), `SiteHasRange R`, row sums `1`.
* "Let `T, T̃` be given by (5.25) with these averages": `T = transformT 𝒬 τ Δ v_* v`, `T̃ = transformT 𝒬̃ τ Δ v_* v` for
  every `τ ≥ 0`, `Δ, v_* ∈ ℂ` and site function `v` (the formula (5.25); the users take `Δ = 0` at a real energy,
  proof of Lemma 16.5). "both within `1/2` of `Id`": `‖T - 1‖ ≤ 1/2`, `‖T̃ - 1‖ ≤ 1/2`. "`V := T⁻¹T̃`"; added conclusion: `T` is
  invertible (so `V` is genuine).
* "Let `ℰ` be a function of `Id - S` with `c₁ min{Id, r²(Id - S)} ⪯ ℰ ⪯ Id`": `IsEnergyFloor S ℰ r c₁` ((6.24): a
  spectral function of `1 - S` with the lower bound) and `PosSemidef (1 - ℰ)`; `r > 0`, `c₁ > 0`.
* "`θ := max{1, R/r}(‖T - Id‖ + ‖T̃ - Id‖)`".
* "Then `𝒞̃_τ = Vᵗ𝒞_τV` where the transfer exists": for every `X` with `IsUnit (1 + τX(1 - S))`,
  `comparisonC T̃ 𝓕 = Vᵀ (comparisonC T 𝓕) V`, `𝓕 = transfer S τ X`.
* "for every `f` and every site matrix `Y`, `‖(T̃ - T)f‖ ≤ Cθ‖ℰ^{1/2}f‖`, `‖VᵗYV - Y‖_ℰ ≤ Cθ(1 + θ)‖Y‖_ℰ`" ((5.55)):
  complex `f`, Euclidean norms, `‖ℰ^{1/2}f‖ = (Re⟨f, ℰf⟩)^{1/2}`; `‖·‖_ℰ = relNorm ℰ`.

Uses: Lemma 16.5 ("Apply Lemma 5.16 to `𝒞_g` and to `𝒞_g - 𝒞_gᵗ`, with `ℰ = ℰ_τ`,
`r = J` and averages of range at most `3ℓ_J`").

Not vacuous: `𝒬 = 𝒬̃ = Id` (range `0 ≤ R`), `T = T̃`, `ℰ = energyForm S τ 0` with `r ≤ τ^{-1/2}`, `c₁ = 1/2` (`M1FloorClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ c₁ : ℝ, 0 < c₁ →
  ∃ C : ℝ, 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ R : ℝ, 1 ≤ R →
  ∀ 𝒬 𝒬' : Matrix Λ Λ ℂ,
    (∀ x y, (𝒬 x y).im = 0 ∧ 0 ≤ (𝒬 x y).re) → (∀ x y, (𝒬' x y).im = 0 ∧ 0 ≤ (𝒬' x y).re) →
    SiteHasRange R 𝒬 → SiteHasRange R 𝒬' →
    𝒬 *ᵥ (fun _ => 1) = (fun _ => 1) → 𝒬' *ᵥ (fun _ => 1) = (fun _ => 1) →
  ∀ (τ : ℝ) (Δ vs : ℂ) (v : Λ → ℂ), 0 ≤ τ →
    let S := walkMatrix c Λ
    let T := transformT 𝒬 τ Δ vs v
    let T' := transformT 𝒬' τ Δ vs v
    matOpNorm (T - 1) ≤ 1 / 2 → matOpNorm (T' - 1) ≤ 1 / 2 →
    let V := T⁻¹ * T'
  ∀ (r : ℝ) (ℰ : Matrix Λ Λ ℂ), 0 < r → IsEnergyFloor S ℰ r c₁ → (1 - ℰ).PosSemidef →
    let θ : ℝ := max 1 (R / r) * (matOpNorm (T - 1) + matOpNorm (T' - 1))
    IsUnit T ∧
      (∀ X : Matrix Λ Λ ℂ, IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
        comparisonC T' (transfer S τ X) = Vᵀ * comparisonC T (transfer S τ X) * V) ∧
      (∀ f : Λ → ℂ, √(∑ x, ‖((T' - T) *ᵥ f) x‖ ^ 2) ≤ C * θ * √((star f ⬝ᵥ (ℰ *ᵥ f)).re)) ∧
      ∀ Y : Matrix Λ Λ ℂ, relNorm ℰ (Vᵀ * Y * V - Y) ≤ ENNReal.ofReal (C * θ * (1 + θ)) * relNorm ℰ Y

end QD.M1Average
