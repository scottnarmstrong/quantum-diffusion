module

public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions
public import QD.Defs.M3.Drift
public import Mathlib.Probability.ConditionalProbability

/-!
# The conditioned law of §13.2 and the data of the square trace (§13.5)

Source: ((13.8)): "Denote by `P'` the law conditional on failure and by `E'` its
expectation. With respect to the filtration of the original driving Brownian motions, completed under `P'`, we have
`H_s = Ĥ_s + ∫_0^s Ḣ_u du`, `E'∫_0^{s_fin} M‖Ḣ_u‖²_HS du ≤ CΘ`. Here `Ḣ` is adapted and supported on the site and
nearest-neighbor blocks. The driving motions of `Ĥ` are independent Brownian motions under `P'`, with increments after every `s`
independent of the information at `s` in this filtration."; §13.6 ((13.26)).

**`P'`.** The paper constructs `P'` as the conditional law `P[· | F]` given the failure event `F` of Proposition 13.2; statements
write it
as Mathlib's `P[|F]` (`ProbabilityTheory.cond`), as `M8LawClaim` does. No definition is added.

**`Ḣ`.** The drift is characterized, not constructed (Föllmer's representation gives one; it is not unique, since the filtration is
only required to contain the original one): `QD.M8.IsLawDrift` is the predicate, `QD.M8.lawEnergy` the energy
`E'∫_0^{s_fin} M‖Ḣ‖²_HS` (a lower integral). Existence with `lawEnergy ≤ CΘ` is `M8LawClaim`
(`QD/Statements/M8/M8LawClaim.lean`), whose conclusion is exactly `∃ ℱ' Ŵ Ḣ, IsLawDrift … ∧ lawEnergy … ≤ CΘ`. The path
`Ĥ_s = QD.hermitianBM S Ŵ s`.

**(13.26).** At each parameter, with `X⁺ = 𝒳(G, G^*)` and `f = 𝟙_{Λ_obs}`: `b`, `q₁`, `q₂`, `Q_f` are §7's
(7.22) quantities (`QD.M3.boxMass`, `QD.M3.boxQ`) at `𝒜 = Λ_obs`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The drift of the conditioned law ((13.8)) -/

/-- `(ℱ', Ŵ, Ḣ)` represent the path `H_s = QD.hermitianBM S W s` under the law `P'` on `[0, s_fin]` as in (13.8)
(§13.2): `ℱ'` contains the original filtration `ℱ` (the paper's completion under `P'`); `Ŵ` is a Brownian family for
`ℱ'` under `P'` (independent Brownian motions, increments after `s` independent of `ℱ'_s`); `Ḣ_u` is `ℱ'_u`-measurable,
Hermitian and supported on the site and nearest-neighbour blocks (`QD.IsRangeOne`); for `P'`-almost every sample `u ↦ Ḣ_u` is
interval-integrable on `[0, s_fin]` (the integral is read); and `P'`-almost surely
`H_s = Ĥ_s + ∫_0^s Ḣ_u du` for all `s ≤ s_fin`, with `Ĥ_s = QD.hermitianBM S Ŵ s`. -/
def IsLawDrift {Ω : Type*} {mΩ : MeasurableSpace Ω} (P' : Measure Ω) (ℱ ℱ' : Filtration ℝ≥0 mΩ) (S : Matrix Λ Λ ℝ)
    (W What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sF : ℝ≥0) : Prop :=
  (∀ t : ℝ≥0, ∀ A : Set Ω, MeasurableSet[ℱ t] A → MeasurableSet[ℱ' t] A) ∧
    IsBrownianFamily P' ℱ' What ∧
    (∀ u : ℝ≥0, Measurable[ℱ' u] (Hdot u)) ∧
    (∀ u ω, (Hdot u ω).IsHermitian ∧ IsRangeOne (Hdot u ω)) ∧
    (∀ᵐ ω ∂P', ∀ p q, IntervalIntegrable (fun u => Hdot u ω p q) volume 0 sF) ∧
    ∀ᵐ ω ∂P', ∀ s : ℝ≥0, s ≤ sF →
      hermitianBM S W s ω = hermitianBM S What s ω + driftIncrement (fun u => Hdot u ω) 0 s

/-- The energy `E'∫_0^{s_fin} M‖Ḣ_u‖²_HS du` of the drift (§13.2), as a lower integral in `[0, ∞]`. -/
noncomputable def lawEnergy {Ω : Type*} {mΩ : MeasurableSpace Ω} (P' : Measure Ω)
    (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sF : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ u in Set.Icc (0 : ℝ) sF, ENNReal.ofReal ((M : ℝ) * hsNorm (Hdot u ω) ^ 2)) ∂P'

/-! ### The data of the square trace ((13.26), §13.6) -/

/-- `b = fᵗX⁺f` with `f = 𝟙_{Λ_obs}` and `X⁺ = 𝒳(G, G^*)` at the parameter with shifted resolvent `G` (§13.6; equal to
`‖P_f G P_f‖²_{2,M}`, a fact recorded with `QD.M3.boxMass`). -/
noncomputable def boxdataMass (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  QD.M3.boxMass (twoRes G Gᴴ) (indicator Λobs)

/-- `q₁ = X⁺f` (§13.6). -/
noncomputable def boxdataQ₁ (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  twoRes G Gᴴ *ᵥ indicator Λobs

/-- `q₂ = (X⁺)ᵗf` (§13.6). -/
noncomputable def boxdataQ₂ (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  (twoRes G Gᴴ)ᵀ *ᵥ indicator Λobs

/-- `Q_f = h⁻²(‖q₁‖₂² + ‖q₂‖₂²)` (§13.6), with `h = h_j` the length at the parameter. -/
noncomputable def boxdataQf (h : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  QD.M3.boxQ h (twoRes G Gᴴ) (indicator Λobs)

end QD.M8
