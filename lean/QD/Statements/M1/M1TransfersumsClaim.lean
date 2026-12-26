module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Text claim `M1TransfersumsClaim` ((5.33), (5.34)): the exact statement

Source: §5.6.
-/

@[expose] public section

open scoped Matrix

namespace QD.M1TransfersumsClaim

/-- **Text claim `M1TransfersumsClaim`**, §5.6.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`).

Clause map (paper clause; Lean form; difference and reason):
* Data: "For opposite signs and `τ > 0`, whenever the indicated inverse exists": `τ > 0`,
  `IsUnit (1 + τX(1 - S))`; `(v, X)` with (5.19) at `τ`, `WardPair S τ Δ v X`; the transform `T_τ` of (5.25)
  with an average `𝒬`. Difference: stated for every `Δ, v_* ∈ ℂ` with `Δ + τv_* ≠ 0` and every average `𝒬` with `𝒬𝟙 = 𝟙`, not only
  for the grid average and the semicircle `v_*`: the derivation uses only `𝒬𝟙 = 𝟙` (proof of Lemma 16.5: "whose derivation uses only
  `𝒬𝟙 = 𝟙`"), and the users apply it with sliding averages and the real `v_*(E)` (proof of Lemma 17.3 "applied with `v_*`
  in the normalization").
* (5.33) (Lemma 17.5): `𝓕_τ = (Id + τX(Id - S))⁻¹(Id - τXS)`.
* "By (5.19), this gives `𝓕_τ(Δ𝟙 + τv) = Δ𝟙`. The same identity holds for `𝓕_τᵗ`".
* (5.34): `𝒞_τ𝟙 = 𝒞_τᵗ𝟙 = α_τ T_τᵗ𝟙`, `𝒞_τ = comparisonC T_τ 𝓕_τ`.
* "The two comparison matrices `𝒞_τ` and `C_τ` have the same sums" (§17.4): `C_τ𝟙 = C_τᵗ𝟙 = α_τ T_τᵗ𝟙` (with `C_τ = centredC`).
* "This holds also for the continuation in (5.22) at `τ' > 0` wherever the transfer is defined": the instance of
  the statement at `τ'` for the data `(v, 𝒴)`, which satisfy `WardPair` at `τ'` (`ResidualClaim`).

Uses: Lemma 14.22 (§14.16), Lemma 6.3, Lemma 11.3,
  Lemma 5.17 (Step 3), Proposition 5.9 (relative error, §11.3), Lemma 16.5 (sliding averages at
`Δ = 0`), Lemma 17.3 (real `v_*`).

Not vacuous: the reference `(v_*𝟙, K_s)` at bulk parameters with `τ > 0` satisfies every hypothesis (`WardPairClaim`,
`MixedReferenceClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒬 : Matrix Λ Λ ℂ, 𝒬 *ᵥ (fun _ => 1) = (fun _ => 1) →
  ∀ τ : ℝ, 0 < τ →
  ∀ Δ vs : ℂ, Δ + τ * vs ≠ 0 →
  ∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
    let S := walkMatrix c Λ
    WardPair S τ Δ v X →
    IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) →
    let F := transfer S τ X
    let T := transformT 𝒬 τ Δ vs v
    let u : Λ → ℂ := fun x => Δ + τ * v x
    let r : Λ → ℂ := alphaTau τ Δ vs • (Tᵀ *ᵥ fun _ => 1)
    F = (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ * (1 - (τ : ℂ) • (X * cplx S)) ∧
      F *ᵥ u = (fun _ => Δ) ∧ Fᵀ *ᵥ u = (fun _ => Δ) ∧
      comparisonC T F *ᵥ (fun _ => 1) = r ∧ (comparisonC T F)ᵀ *ᵥ (fun _ => 1) = r ∧
      centredC S τ X T *ᵥ (fun _ => 1) = r ∧ (centredC S τ X T)ᵀ *ᵥ (fun _ => 1) = r

end QD.M1TransfersumsClaim
