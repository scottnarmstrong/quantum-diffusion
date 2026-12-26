module

public import QD.Defs.Observables.Position
public import QD.Defs.M13.Multiplier
public import QD.Defs.Setting.Boundary
public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import QD.Defs.Model.Hamiltonian

/-!
# The operator `Υ_q(t)`, admissible windows, the Fourier transform on `ℝ`, the vectors of Proposition 20.2, the averaged norm (§20)

* The middle factor `e^{iq·x/r}` ("where the middle factor acts by multiplication and `q ∈ ℝ³`") is the operator `𝗆_q`
  of Proposition 3.7, `QD.phaseMultiplier M q r` (`QD/Defs/Setting/Boundary.lean`); not redefined here.
* `upsilonOp Φ χ₁ χ₂ E δ r q t` ((20.1) ): "For two smooth profiles `χ₁, χ₂` of bounded support, a center `E ∈ ℝ` and a
  width `δ > 0`, let `F_j(λ) := χ_j((λ - E)/δ)` … `Υ_q(t) := δ^{-1} F₁(H)^* e^{ir²tH} e^{iq·x/r} e^{-ir²tH} F₂(H)`." Functions of `H`
  through the Borel calculus `Φ` (conventions: `F_j(H) = Φ (filterFn χ_j E δ)`, `e^{-isH} = evol Φ s`). **Side condition:**
  `δ > 0` (Lean's `0⁻¹ = 0`).
* `IsAdmissibleCenter margin χ E δ`: "`E + δ supp χ`, enlarged by the margin on both sides, lies in `(-2, 2)`";
  `supp` is the closed support `tsupport`. For a pair the condition is imposed on both profiles.
* The Hilbert–Schmidt norm without division by `M` is `hsNorm`.
* `fourierR w ω = ∫ e^{-iωθ} w(θ) dθ` (Proposition 20.2 "`f̂(ω) := ∫_ℝ e^{-iωθ} f(θ) dθ`"; vector-valued `w` as in Lemma 21.2).
* `freezeU`, `freezeW` (Proposition 20.2 ): `U_λ := e^{-ir²tH} f((H - λ)/δ') F(H) ψ`, `W_λ := F(λ) e^{-ir²tH} f((H - λ)/δ') ψ`
  with `F(λ) = χ((λ - E)/δ)`; `freezeMeasure δ' f` is the measure `dλ/(δ' ∫ f²)` of the space `L²(ℝ, dλ/(δ'∫f²); 𝓗)`.
  **Side conditions:** `0 < δ' ≤ δ`, `∫ f² > 0`.
* `avNormSq P T` (proof of Lemma 20.4, inside the proof of Lemma 20.4, reused in Lemma 20.5):
  `‖Φ‖²_av := 𝔼 M^{-1} ∑_x ‖Φ_{x0}‖²_HS` for a random bounded operator `T : Ω → (𝓗 →L 𝓗)`. **Side condition:** the sum and the
  expectation are finite (Lean's `tsum` and integral are `0` otherwise); the paper uses it for bounded operators whose columns are
  square summable.
* `distanceCutoffEntry ζ R T` (used again in the proof of Lemma 20.5): the matrix of
  `(Φ_{≤R})_{xy} := ζ((x - y)/R) Φ_xy`, as entries on `ℤ³ × Fin M` (that it is the matrix of a bounded operator, of norm at most
  `(2π)^{-3}‖ζ̂‖_{L¹}‖Φ‖`, is the claim proved there).
-/

@[expose] public section

open MeasureTheory Complex
open scoped InnerProductSpace

namespace QD

variable {M : ℕ}

/-- **The operator** `Υ_q(t) = δ^{-1} F₁(H)^* e^{ir²tH} e^{iq·x/r} e^{-ir²tH} F₂(H)` ((20.1), §20), with
`F_j = χ_j((· - E)/δ)`, the functions of `H` given by the Borel calculus `Φ`, and the middle factor
`𝗆_q = QD.phaseMultiplier M q r`. -/
noncomputable def upsilonOp (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ₁ χ₂ : ℝ → ℝ) (E δ r : ℝ) (q : R3) (t : ℝ) :
    Hil M →L[ℂ] Hil M :=
  ((δ : ℂ)⁻¹) • (ContinuousLinearMap.adjoint (Φ (filterFn χ₁ E δ)) ∘L evol Φ (-(r ^ 2 * t)) ∘L phaseMultiplier M q r ∘L
    evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ₂ E δ))

/-- **Admissible centre and width** for a profile (§20): `E + δ supp χ`, enlarged by the margin on both sides, lies in
`(-2, 2)`. -/
def IsAdmissibleCenter (margin : ℝ) (χ : ℝ → ℝ) (E δ : ℝ) : Prop :=
  ∀ θ ∈ tsupport χ, ∀ u : ℝ, |u| ≤ margin → E + δ * θ + u ∈ Set.Ioo (-2 : ℝ) 2

/-- The Fourier transform `ŵ(ω) = ∫_ℝ e^{-iωθ} w(θ) dθ` (Proposition 20.2, Lemma 21.2), for `w` with values in a complex normed
space. -/
noncomputable def fourierR {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (w : ℝ → V) (ω : ℝ) : V :=
  ∫ θ : ℝ, cexp (-(I * (ω : ℂ) * (θ : ℂ))) • w θ

/-- The vector `U_λ = e^{-ir²tH} f((H - λ)/δ') F(H) ψ` of Proposition 20.2, `F(λ) = χ((λ - E)/δ)`. -/
noncomputable def freezeU (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ f : ℝ → ℝ) (E δ δ' r t : ℝ) (ψ : Hil M) (s : ℝ) : Hil M :=
  evol Φ (r ^ 2 * t) (Φ (filterFn f s δ') (Φ (filterFn χ E δ) ψ))

/-- The vector `W_λ = F(λ) e^{-ir²tH} f((H - λ)/δ') ψ` of Proposition 20.2, `F(λ) = χ((λ - E)/δ)`. -/
noncomputable def freezeW (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ f : ℝ → ℝ) (E δ δ' r t : ℝ) (ψ : Hil M) (s : ℝ) : Hil M :=
  filterFn χ E δ s • evol Φ (r ^ 2 * t) (Φ (filterFn f s δ') ψ)

/-- The measure `dλ/(δ' ∫_ℝ f²)` on `ℝ` of Proposition 20.2. -/
noncomputable def freezeMeasure (δ' : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (δ' * ∫ θ, f θ ^ 2))⁻¹ • volume

/-- The averaged norm `‖Φ‖²_av = 𝔼 M^{-1} ∑_x ‖Φ_{x0}‖²_HS` of a random bounded operator (proof of Lemma
20.4). -/
noncomputable def avNormSq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Hil M →L[ℂ] Hil M) : ℝ :=
  ∫ ω, (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M (T ω) x 0) ^ 2 ∂P

/-- The matrix of the distance cutoff `(Φ_{≤R})_{xy} = ζ((x - y)/R) Φ_xy` (proof of Lemma 20.4), as entries on
`ℤ³ × Fin M`. -/
noncomputable def distanceCutoffEntry (ζ : R3 → ℝ) (R : ℝ) (T : Hil M →L[ℂ] Hil M) : Mat M :=
  fun a b => (ζ (R⁻¹ • (Site.toE a.1 - Site.toE b.1)) : ℂ) * ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ

end QD
