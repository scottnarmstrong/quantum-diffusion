module

public import QD.Defs.M8.Law
public import QD.Defs.M8.Stopping

/-!
# The probabilistic setting of the statements of section M8 (§13.2)

`ForallLawSample S 𝒬 … s_fin body` quantifies over the sample setting that the statements of section M8 share: a probability space
`(Ω, P)` with a filtration `ℱ` and a Brownian family `W`, the final time `s_F = s_fin`, a conditioning event `F` of positive
probability, the representation `(ℱ', Ŵ, Ḣ)` of the path under the law `P[|F]` (`QD.M8.IsLawDrift`, e.m8.law), and the corrections
`Ỹ` (adapted to `ℱ'`, chosen by `QD.M8.IsCorrectionRule` along `Ĥ = QD.hermitianBM S Ŵ`) with the initial values `g₀`; `body`
states the claim about these objects. It is an `abbrev`, so its binders are introduced as if written out.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.Lib.M8LawSetting

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The sample setting of section M8**: for every probability space, Brownian family, final time `s_F = s_fin`, event `F` with
`P F ≠ 0`, law representation `(ℱ', Ŵ, Ḣ)` under `P[|F]` and corrections `Ỹ` following the rule, with initial values `g₀`, the
claim `body` holds. -/
abbrev ForallLawSample (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (qpol qStar : ℕ) (c₁ C₁ sFin : ℝ)
    (body : (Ω : Type) → (mΩ : MeasurableSpace Ω) → Measure Ω → Filtration ℝ≥0 mΩ →
      (LatticeDirection M → ℝ≥0 → Ω → ℝ) → ℝ≥0 → Set Ω → Filtration ℝ≥0 mΩ → (LatticeDirection M → ℝ≥0 → Ω → ℝ) →
      (ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → (Ω → ℕ → Λ → ℂ) →
      (Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) → Prop) : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ sF : ℝ≥0, (sF : ℝ) = sFin →
  ∀ F : Set Ω, MeasurableSet F → P F ≠ 0 →
  ∀ (ℱ' : Filtration ℝ≥0 mΩ) (What : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    M8.IsLawDrift P[|F] ℱ ℱ' S W What Hdot sF →
  ∀ (g₀ : Ω → ℕ → Λ → ℂ) (Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    (∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ))) →
    (∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar c₁ C₁
      (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)) →
  body Ω mΩ P ℱ W sF F ℱ' What Hdot g₀ Ytilde

end QD.Lib.M8LawSetting
