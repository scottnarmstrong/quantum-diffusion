module

public import QD.Defs.M1.Shifted

/-!
# Transforms, transfer and comparison matrices, energy forms, distances, relative error (§§3, 5, 6)

All formulas are literal and total (Lean's matrix inverse is `0` on singular matrices, division by `0` is `0`). The paper defines
each object only where its inverses exist; the conditions statements must assert are listed in each docstring. The transpose `ᵀ`
never conjugates (§5.5). `𝒬` is an averaging matrix (`QD.cellAverage` of a grid).

Sources: §3.1 ((3.1), `‖·‖_τ`, `‖·‖_𝒰`, the relative error, the distance from the walk) ((5.25), (5.26), (5.27), (5.28)), §5.6
((5.32),
(5.35), (5.36)), §5.7 ((5.38)), proof of Lemma 5.11 ((5.46)),
§5.9 ((5.56)), §6.2 ((6.10), (6.11), (6.12)).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `α_τ = Δ/(Δ + τ v_*)` (§5.5, §3.1). Defined for `|Δ| + τ > 0`. -/
noncomputable def alphaTau (τ : ℝ) (Δ vStar : ℂ) : ℂ :=
  Δ / (Δ + τ * vStar)

/-- The transform `T_τ = 1 + τ/(Δ + τ v_*) · diag(v - v_* 𝟙) 𝒬` (§5.5, §3.1, §6.2). At a real
conjugate pair (`Δ = 0`) it is `1 + diag(v/v_* - 𝟙) 𝒬` (§5.6). -/
noncomputable def transformT (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vStar : ℂ) (v : σ → ℂ) : Matrix σ σ ℂ :=
  1 + ((τ : ℂ) / (Δ + τ * vStar)) • (Matrix.diagonal (fun x => v x - vStar) * 𝒬)

/-- `𝒮_τ = 1 + S(T_τ - 1)` (§5.5; `ℒ` of §6.2; `1 + S(T - 1)` of §3.1). -/
def transformS (S : Matrix σ σ ℝ) (T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  1 + cplx S * (T - 1)

/-- The comparison matrix `C_τ = 𝒮_τᵗ (1 - τ X S) T_τ` (§5.5, §6.2 with `𝒴` for `X`). -/
def centredC (S : Matrix σ σ ℝ) (τ : ℝ) (X T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * T

/-- The centred comparison matrix `C°_τ = C_τ - α_τ diag(T_τᵗ 𝟙)` (§5.5, §6.2). -/
noncomputable def centredCirc (S : Matrix σ σ ℝ) (τ : ℝ) (Δ vStar : ℂ) (X T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  centredC S τ X T - alphaTau τ Δ vStar • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)

/-- The energy form `ℰ_{τ,a} = (1 - S + a)(1 - S + a + τ)⁻¹` (§5.5 with `a = |Δ|` ). With `a = 0` it is the
form `Φ = (1 - S)(1 - S + τ)⁻¹` of `‖·‖_τ` in §3.1; with `a = |Δ|` the form `Φ` of the distance from the walk
. The inverse exists for `a + τ > 0` and `0 ⪯ S ⪯ 1`. -/
noncomputable def energyForm (S : Matrix σ σ ℝ) (τ a : ℝ) : Matrix σ σ ℂ :=
  (1 - cplx S + (a : ℂ) • 1) * (1 - cplx S + ((a + τ : ℝ) : ℂ) • 1)⁻¹

/-- The complex reference for the transfer at `X = K_s`, `ℰ^Δ_τ = (1 - S + Δ/v_*)(1 - S + τ + Δ/v_*)⁻¹` (§5.9). -/
noncomputable def mixedEnergy (S : Matrix σ σ ℝ) (τ : ℝ) (Δ vStar : ℂ) : Matrix σ σ ℂ :=
  (1 - cplx S + (Δ / vStar) • 1) * (1 - cplx S + ((τ : ℂ) + Δ / vStar) • 1)⁻¹

/-- The transfer matrix `𝓕_τ = 1 - (1 + τ X (1 - S))⁻¹ τ X` (§3.1, §5.6, §6.2). Defined where
`1 + τ X (1 - S)` is invertible: statements assert `IsUnit (1 + τ X (1 - S))`. -/
noncomputable def transfer (S : Matrix σ σ ℝ) (τ : ℝ) (X : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  1 - (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ * ((τ : ℂ) • X)

/-- The comparison matrix `𝒞_τ = T_τᵗ 𝓕_τ T_τ` (§3.1, §5.6), from the transform `T` and the transfer
`F = 𝓕_τ`. -/
def comparisonC (T F : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  Tᵀ * F * T

/-- `𝒦 = T^{-t} (1 - S) T⁻¹` (§5.6); defined for invertible `T` (statements assert it). -/
noncomputable def refK (S : Matrix σ σ ℝ) (T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (T⁻¹)ᵀ * (1 - cplx S) * T⁻¹

/-- `𝓕_{*,τ} = 𝒦(𝒦 + τ)⁻¹` (§5.6), from `K = 𝒦`. -/
noncomputable def refF (τ : ℝ) (K : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  K * (K + (τ : ℂ) • 1)⁻¹

/-- The reference form `𝒰_τ = Tᵗ 𝓕_{*,τ} T` of §5 (§5.6). Statements reading it assert `IsUnit T` and
`IsUnit (1 - S + τ TᵗT)` (equivalently `𝒦 + τ` invertible); under both it equals `QD.formU S τ T`, and for real invertible
`T` with `0 ⪯ S ⪯ 1`, `τ > 0` the second follows from the first. -/
noncomputable def refU (S : Matrix σ σ ℝ) (τ : ℝ) (T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  Tᵀ * refF τ (refK S T) * T

/-- The relative error `ε(τ) = ‖𝒞_τ - 𝒰_τ‖_{𝒰_τ}` of a real conjugate pair (§5.6, (5.36)), with `𝒞_τ` from the
transfer of `X` and `𝒰_τ = QD.refU`. Defined when the transfer is defined and `T` is invertible (statements assert
`IsUnit (1 + τ X (1 - S))` and `IsUnit T`; the paper's setting is `Δ = 0`, `v > 0`, `X ≥ 0` entrywise, (5.19)). -/
noncomputable def relError (S : Matrix σ σ ℝ) (τ : ℝ) (T X : Matrix σ σ ℂ) : ℝ≥0∞ :=
  relNorm (refU S τ T) (comparisonC T (transfer S τ X) - refU S τ T)

/-- The minimum `Ψ - τ Ψ (1 - S + τ Ψ)⁻¹ Ψ` of the quadratic problem (5.46) (proof of Lemma 5.11) for a real symmetric
positive definite `Ψ`. -/
noncomputable def generalMinForm (S : Matrix σ σ ℝ) (τ : ℝ) (Ψ : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  Ψ - (τ : ℂ) • (Ψ * (1 - cplx S + (τ : ℂ) • Ψ)⁻¹ * Ψ)

/-- The objective of (5.46) (proof of Lemma 5.11), `⟨f - w, Ψ(f - w)⟩ + τ⁻¹⟨w, (1 - S)w⟩`, for real `f, w`
(the first term of (5.44) with `TᵗT` replaced by `Ψ`). -/
noncomputable def generalMinObjective (S : Matrix σ σ ℝ) (τ : ℝ) (Ψ : Matrix σ σ ℝ) (f w : σ → ℝ) : ℝ :=
  (f - w) ⬝ᵥ (Ψ *ᵥ (f - w)) + τ⁻¹ * (w ⬝ᵥ ((1 - S) *ᵥ w))

/-- `w` minimizes `QD.generalMinObjective S τ Ψ f` over `ℝ^Λ` (the minimizer of (5.46), characterized). -/
def IsGeneralMinimizer (S : Matrix σ σ ℝ) (τ : ℝ) (Ψ : Matrix σ σ ℝ) (f w : σ → ℝ) : Prop :=
  ∀ w' : σ → ℝ, generalMinObjective S τ Ψ f w ≤ generalMinObjective S τ Ψ f w'

/-- The paper's formula for the minimizer of (5.46) (proof of Lemma 5.11), `w = τ(1 - S + τΨ)⁻¹Ψ f`. That it is the
(unique) minimizer, and that the minimum is `⟨f, (Ψ - τΨ(1 - S + τΨ)⁻¹Ψ) f⟩` (`QD.generalMinForm`), is a separate statement
("by the normal equation"), for real symmetric positive definite `Ψ`, `τ > 0` and symmetric `0 ⪯ S ⪯ 1` (statements assert
them; then
`1 - S + τΨ` is invertible). -/
noncomputable def generalMinimizer (S : Matrix σ σ ℝ) (τ : ℝ) (Ψ : Matrix σ σ ℝ) (f : σ → ℝ) : σ → ℝ :=
  τ • ((1 - S + τ • Ψ)⁻¹ *ᵥ (Ψ *ᵥ f))

/-- `𝒫 = Tᵗ T` (§3.1). -/
def formP (T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  Tᵀ * T

/-- The reference form of §3, `𝒰 = 𝒫 - τ 𝒫 (1 - S + τ 𝒫)⁻¹ 𝒫` with `𝒫 = Tᵗ T` (§3.1, (3.1); the same matrix as
(6.12)). Used for `s < 1` at `z₂ = z̄₁` or at a real energy, where `1 - S + τ 𝒫` is positive definite. -/
noncomputable def formU (S : Matrix σ σ ℝ) (τ : ℝ) (T : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  generalMinForm S τ (formP T)

/-- The distance `dist_τ` between two data `(v, X)` and `(v', X')` at the same opposite-sign parameters, time and grid
(§5.5, (5.28)): `‖diag([v]) 𝒬‖ + (τ + |Δ|) ‖[X]‖ + ‖[C_τ]‖_τ`, with `‖·‖_τ` the relative norm of
`ℰ_{τ,|Δ|}` and `C_τ` of each datum built from its own transform. Value in `[0, ∞]`. With `(v', X') = (v_* 𝟙, K_s)` it is the
distance from the walk `𝖽(z₁, z₂)` of §3.1. -/
noncomputable def distOpp (S : Matrix σ σ ℝ) (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vStar : ℂ) (v : σ → ℂ) (X : Matrix σ σ ℂ)
    (v' : σ → ℂ) (X' : Matrix σ σ ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (matOpNorm (Matrix.diagonal (fun x => v x - v' x) * 𝒬)) + ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - X')) +
    relNorm (energyForm S τ ‖Δ‖)
      (centredC S τ X (transformT 𝒬 τ Δ vStar v) - centredC S τ X' (transformT 𝒬 τ Δ vStar v'))

/-- The distance `dist_τ = (τ + η) ‖[X]‖` for equal signs (§5.5). -/
noncomputable def distSame (τ η : ℝ) (X X' : Matrix σ σ ℂ) : ℝ :=
  (τ + η) * matOpNorm (X - X')

/-- `Υ = ι + (1 - ι) ℰ_τ` (§5.7, (5.38)), from `ι = τ'/τ` and the energy form `ℰ = ℰ_τ`. -/
def interpUpsilon (ι : ℝ) (ℰ : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (ι : ℂ) • 1 + ((1 - ι : ℝ) : ℂ) • ℰ

/-- `𝒲 = ι Ψ + (1 - ι) Φ` (§5.7, (5.38)). -/
def interpW (ι : ℝ) (Φ Ψ : Matrix σ σ ℂ) : Matrix σ σ ℂ :=
  (ι : ℂ) • Ψ + ((1 - ι : ℝ) : ℂ) • Φ

end QD
