module

public import QD.Defs.M16.Spread

/-!
# Examples for the definitions of `QD.Defs.M16` (§22)

* `χ_0 = χ`, `χ_1(θ) = θ χ(θ)`.
* For `l = 0`: `p(θ) = ψ|_{𝖢⁺}` for every `θ`, and `(χp)^∧(ω) = χ̂(ω) ψ|_{𝖢⁺}`.
* Weak: for `Y₀ = 0` the mass `𝒵` is `0` and `Γ`, `ρ_t` are the zero measure (the case excluded by `𝒵 > 0`); `Π_t = 0` for
  `μ = 0`. A nondegenerate `Γ` needs a computed boundary value `Y₀` and a Fourier transform of a profile.
-/

@[expose] public section

open MeasureTheory Complex

namespace QD.M16Examples

example (χ : ℝ → ℝ) : monomialProfile 0 χ = χ := by
  ext θ
  simp [monomialProfile]

example (χ : ℝ → ℝ) (θ : ℝ) : monomialProfile 1 χ θ = θ * χ θ := by
  simp [monomialProfile]

/-- For `l = 0`, `p(θ) = w₀ = ψ` restricted to `𝖢⁺`. -/
example (M : ℕ) (H : Mat M) (x₀ : Site) (E δ : ℝ) (ψ : Hil M) (θ : ℝ) :
    spreadPoly H x₀ 0 E δ ψ θ = restrictToCube (shellBall x₀ 1) ψ := by
  simp [spreadPoly, spreadCoeff]

/-- For `l = 0`, `(χp)^∧(ω) = χ̂(ω) ψ`. -/
example (M : ℕ) (H : Mat M) (x₀ : Site) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ) (ω : ℝ) :
    spreadTransform H x₀ 0 E δ ψ χ ω =
      fourierR (fun θ => (χ θ : ℂ)) ω • restrictToCube (shellBall x₀ 1) ψ := by
  simp [spreadTransform, spreadCoeff, monomialProfile]

/-- Weak: for `Y₀ = 0` the mass vanishes and `Γ = 0`. -/
example (M : ℕ) (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ) :
    spreadMass H x₀ l E δ ψ χ 0 = 0 ∧ spreadLaw H x₀ l E δ ψ χ 0 = 0 := by
  simp [spreadMass, spreadLaw]

example (M : ℕ) (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (r t : ℝ) : spreadComparison H x₀ l E δ ψ χ 0 D r t = 0 := by
  simp [spreadComparison, spreadMass, spreadLaw]

example (M : ℕ) (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ : ℝ) (ψ : Hil M) (x₀ : Site)
    (DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (r t : ℝ) : mixtureComparison Φ 0 χ E δ ψ x₀ DM r t = 0 := by
  simp [mixtureComparison]

end QD.M16Examples
