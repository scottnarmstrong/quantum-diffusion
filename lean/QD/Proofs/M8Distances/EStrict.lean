module

public import QD.Proofs.M8Distances.ESample

/-!
# Lemma 13.8, the strict-bounds step as one proposition: the strict bounds at a reached right side (proof of Lemma 13.8)

`QD.M8Distances.StrictRight` is the part-D hypothesis of the assembly `distances_of_C` (the assembly): in the setting and constant
order
of `QD.M8Distances.Stmt` (with `C_dist ≥ 1` and the mesh exponent `C_m` chosen after `q_pol`, before `q*₀`), for the distance bound
`K = C_dist μ₀ + Cℓ_in^{-0.014}`, outside an event `B` of `P'`-probability `≤ ε/5` (the damping event of Step 4 and any null
sets), at every sample with continuous `Ĥ` lying outside the events of Step 3 (`CSample`, exponent `C_m`), the strict bounds hold
at the right side of every reached `t ∈ [s₀, s_fin]` whose earlier sides (`EarlierGood`) and left side (`SideGood`) are good.

Its proof (the strict-bounds step) is the chain of the plan: blocks by `block_right_lt`, distances by `distOpp_interleave_le`/
`distSame_interleave_le` over `exists_corrEnum` (jump links from `correction_jumps`, interval links from `IntervalConcl` at the
correction times via `distOpp_horizon_left`/`distSame_horizon_left`, last link by `mesh_last_step`), displacement errors by
(13.21) (Step 4) and the displacement jump at a correction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

/-- **Strict bounds: the strict bounds at a reached right side, outside an event of probability `≤ ε/5`.** See the module
docstring. -/
def StrictRight : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ Cdist : ℝ, 1 ≤ Cdist ∧
  ∃ μmax : ℝ, 0 < μmax ∧ μmax ≤ 1 / 16 ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μmax →
  ∃ μ₀max : ℝ, 0 < μ₀max ∧ μ₀max < μ ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀max →
  ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
  ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
  ∃ Cm : ℕ, ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
  ∀ Cgrid : ℝ, 0 < Cgrid →
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
  ∀ E : ℝ, E ∈ Set.Icc a b →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
  M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let ℓin := M8.ellIn M Θ
    let s₀ := M8.startTime ℓin
    let sFin := M8.finTime ℓ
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
    let P' := P[|F]
    let Hhat : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω s => hermitianBM S What s.toNNReal ω
    let RL : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let RR : Ω → ℝ → Prop := fun ω t =>
      M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (Hhat ω) (Ytilde ω) (g₀ ω) t
    let G0 : Ω → ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω j =>
      shiftedResolvent (Hhat ω s₀) S s₀ (M8.param E ℓ j) (g₀ ω j)
    let K := Cdist * μ₀ + C * ℓin ^ (-0.014 : ℝ)
    ∃ B : Set Ω, P' B ≤ ENNReal.ofReal (ε / 5) ∧ ∀ ω, ω ∉ B → Continuous (Hhat ω) →
      CSample S 𝒬 E ℓ ℓin K Cm (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) →
      ∀ t, s₀ ≤ t → t ≤ sFin → RR ω t → EarlierGood S 𝒬 E ℓ ℓin K (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) t →
        SideGood S 𝒬 E ℓ ℓin K (G0 ω) (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) t) t →
        SideGoodLt S 𝒬 E ℓ ℓin K (G0 ω) (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t) t

end QD.M8Distances
