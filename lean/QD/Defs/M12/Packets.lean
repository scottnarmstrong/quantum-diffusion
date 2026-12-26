module

public import QD.Defs.M11.Response

/-!
# The symbol, the seven frequencies, the wave packets, their averages and the observation of §17

Sources: Proposition 17.1 (the pairing `r^{-5} ∑_{x,y∈Λ} f₂(x/r) X_{xy} f₁(y/r)` of (17.4), "The pairing
is bilinear"), §17.3 ("For `(ρ, a)` satisfying (17.13) and `v_* ∈ [v_0, 1]` let (17.19)
`Φ_{v_*}(ρ, a; ξ) := ρ²/(ξᵗaξ + ρ/v_*)` … `𝒦 := {0, e₁, e₂, e₃, e₁+e₂, e₁+e₃, e₂+e₃}` … Fix a real smooth function `f₀` supported in
the unit ball with `‖f₀‖_{L²(ℝ³)} = 1`. For `ξ ∈ 𝒦` and `R ≥ 1` let `f_{ξ,R}(x) := R^{-3/2} f₀(x/R) e^{iξ·x}`. … (17.20)
`Φ_{R,v_*}(ρ, a)_ξ := (2π)^{-3} ∫ Φ_{v_*}(ρ, a; ξ + ξ'/R) |f̂₀(ξ')|² dξ'`"), proof of Proposition 17.2 (17.25).

The Fourier transform is `QD.fourierR3` (`f̂(ξ) = ∫ e^{-iξ·x} f(x) dx`, proof of Proposition 16.2 ). The matrices `X` of the pairing are
complex site matrices on the cube `Λ` (`QD.twoRes`, or the continuation `QD.continuation`).
-/

@[expose] public section

namespace QD

/-- The symbol `Φ_{v_*}(ρ, a; ξ) = ρ²/(ξᵗaξ + ρ/v_*)` ((17.19), §17.3). -/
noncomputable def responseSymbol (vstar ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ ^ 2 / (dotProduct (WithLp.ofLp ξ) (a.mulVec (WithLp.ofLp ξ)) + ρ / vstar)

/-- The seven frequencies `𝒦 = {0, e₁, e₂, e₃, e₁+e₂, e₁+e₃, e₂+e₃}` (§17.3), indexed in this order. -/
noncomputable def packetFrequency : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1,
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 2 1,
    EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1]


noncomputable def wavePacket (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((R ^ (-(3 / 2 : ℝ)) * f₀ (R⁻¹ • x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((inner ℝ ξ x : ℝ) : ℂ))

/-- The average `Φ_{R,v_*}(ρ, a)_ξ = (2π)^{-3} ∫ Φ_{v_*}(ρ, a; ξ + ξ'/R) |f̂₀(ξ')|² dξ'` ((17.20), §17.3) of the symbol
near the frequency `ξ`, for the profile `f₀`. -/
noncomputable def packetAverage (vstar : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (R ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi) ^ (-3 : ℤ) *
    ∫ ξ', responseSymbol vstar ρ a (ξ + R⁻¹ • ξ') * ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2

/-- The bilinear pairing `r^{-5} ∑_{x,y∈Λ} f₂(x/r) X_{xy} f₁(y/r)` of the first line of (17.4) (Proposition 17.1) of the tests
`f₂`,
`f₁` with a site matrix `X` on `Λ`. -/
noncomputable def testPairing {Λ : Finset Site} (r : ℝ) (f₂ : EuclideanSpace ℝ (Fin 3) → ℂ) (X : Matrix Λ Λ ℂ)
    (f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) : ℂ :=
  ((r ^ (-5 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, ∑ y : Λ, sampleScaled r f₂ x.1 * X x y * sampleScaled r f₁ y.1

/-- The observation ((17.25), proof of Proposition 17.2) of the frequency `ξ`:
`r^{-5} ∑_{x,y∈Λ} conj(f_{ξ,R}(x/r)) X_{xy} f_{ξ,R}(y/r)`, with `X = X₁(E + ir^{-2}, E - ir^{-2})`. -/
noncomputable def packetObservation {Λ : Finset Site} (r : ℝ) (f₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (R : ℝ) (X : Matrix Λ Λ ℂ) : ℂ :=
  testPairing r (fun x => star (wavePacket f₀ ξ R x)) X (wavePacket f₀ ξ R)

end QD
