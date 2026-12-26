module

public import QD.Proofs.M8Distances.Step3Tails
public import QD.Proofs.M8Distances.CBound

/-!
# Lemma 13.8, Step 3, Step 3: the statement of the localized `C°` tail at the stop

`LocCircBound`: on an interval with `h̃_in ≤ 2h_in` (`η ≤ 3(1 - s_in)`), in a `StopSet` on `[s_in, σ]` with the insertion
boxes of the correction rule at `s_in` (sides between `c₁h̃` and `C₁h̃`, `h̃ = h̃(s_in)`), the `C°` failure set of
`event_le_of_tails` at the horizon `s₁` and the threshold `β_C = ℓ_in^{-0.014}/(3C_f K_corr)` has probability
`≤ ε/(4D)` for `0 < D ≤ 15ℓ_in^{C_m + 3}`. Constants in the order of `CIntervalBound`: `ε₂₀` after `c_*, a, b, c₁, C₁, C_f`;
`q₀` (the order `q_*` must exceed) after `C_vol`; `L₀` after `C_m, C_grid, ε`. It is the hypothesis `hloc` of
`sampleBound_of_loc` (proved by `locCircBound_holds`).

`SampleBound`: the bound at a sample of the stop (the four failure sets of `event_le_of_tails`), the hypothesis of
`perInterval_of_sample`, proved from `LocCircBound` by `sampleBound_of_loc`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

/-- **The localized `C°` tail at the stop** (statement). See the module docstring. -/
def LocCircBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ → ∀ Cf : ℝ, 1 ≤ Cf →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧ ∀ Cvol : ℝ, 0 < Cvol → ∃ q₀ : ℝ, ∀ Cm : ℕ, ∀ Cgrid : ℝ, 0 < Cgrid → ∀ ε : ℝ, 0 < ε →
  ∃ L₀ : ℝ, ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → ℓin ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
  ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≤ ℓin ^ Cvol → (M8.sideLength ℓ : ℝ) ^ 3 ≤ ℓin ^ Cvol →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * ℓin →
  ∀ E η : ℝ, E ∈ Icc a b → 0 < η → η ≤ 1 → ∀ qs : ℕ, q₀ ≤ qs →
  ∀ sa s₁ : ℝ≥0, M8.startTime ℓin ≤ sa → sa ≤ s₁ → (s₁ : ℝ) < 1 → 1 - (sa : ℝ) ≤ 4 * (1 - s₁) →
    η ≤ 3 * (1 - (sa : ℝ)) → (∀ t : ℝ, (sa : ℝ) ≤ t → t ≤ s₁ → ℓin / 2 ≤ heightLength (1 - t) η) →
  ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : ℝ≥0 → Ω → Λ → ℂ} {ε₂ : ℝ}, StopSet P ℱ W c 𝒢 (M8.sideLength ℓ) qs ℓin ε₂ E η sa σ H' g → 0 < ε₂ →
    ε₂ ≤ ε₂₀ →
  ∀ {N : ℕ} (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ),
    M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - (sa : ℝ)) 0) B assign xQ →
  ∀ D : ℝ, 0 < D → D ≤ 15 * ℓin ^ ((Cm : ℝ) + 3) →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω => shiftedResolvent (H' u ω) S u z (g u ω)
    P {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ min (σ ω) s₁ ∧
        ENNReal.ofReal (ℓin ^ (-0.014 : ℝ) / (3 * Cf * kCorr ℓ ℓin)) < relNorm (energyForm S (1 - s₁) η)
        (Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s₁) Δ vs (M7.contPoint S t s₁ (G t ω) (G t ω)ᴴ)) -
          Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s₁) Δ vs (M7.contPoint S sa s₁ (G sa ω) (G sa ω)ᴴ)))} ≤
      ENNReal.ofReal (ε / (4 * D))

/-- **The bound at a sample of the stop** (statement): in a `StopSet` on `[s_a, σ]` with `σ`, `H'`, `g` of
`exists_stopSet` (the null set `N` and the agreement `hle` with the comparison path `Hc`), with the insertion boxes of the
correction rule at `s_a`, the samples with a reached left side `t ∈ (s_a, s_b)` failing `IntervalConcl` at the horizon `s'`
have probability `≤ ε/D`. Constants as in `LocCircBound` (`μ₁` after `c_*, a, b, c₁, C₁`). It is the hypothesis of
`perInterval_of_sample` (proved by `sampleBound_of_loc`). -/
def SampleBound : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∃ μ₁ : ℝ, 0 < μ₁ ∧ ∀ Cvol : ℝ, 0 < Cvol → ∃ q₀ : ℝ, ∀ Cm : ℕ, ∀ Cgrid : ℝ, 0 < Cgrid → ∀ ε : ℝ, 0 < ε →
  ∃ L₀ : ℝ, ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → ℓin ≤ ℓ → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
  ∀ M : ℕ, 1 ≤ M → (M : ℝ) ^ 2 ≤ ℓin ^ Cvol → (M8.sideLength ℓ : ℝ) ^ 3 ≤ ℓin ^ Cvol →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ (M8.sideLength ℓ) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * ℓin →
  ∀ E η : ℝ, E ∈ Icc a b → 0 < η → η ≤ 1 → ∀ qs : ℕ, q₀ ≤ qs →
  ∀ (sa sb s₁ : ℝ≥0) (s' : ℝ), M8.startTime ℓin ≤ sa → sa < sb → (sb : ℝ) < 1 → s' ≤ 1 → (s₁ : ℝ) = min s' sb →
    sa ≤ s₁ → 1 - (sa : ℝ) ≤ 4 * (1 - sb) → (∀ t : ℝ, (sa : ℝ) ≤ t → t ≤ sb → ℓin / 2 ≤ heightLength (1 - t) η) →
  ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : ℝ≥0 → Ω → Λ → ℂ} {μ : ℝ} (Hc : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (N : Set Ω) (RL : Ω → ℝ → Prop),
    StopSet P ℱ W c 𝒢 (M8.sideLength ℓ) qs ℓin μ E η sa σ H' g → 0 < μ → μ ≤ μ₁ → P N = 0 →
    (∀ ω, ω ∉ N → ∀ t : ℝ, (sa : ℝ) < t → t < sb → RL ω t →
      t ≤ σ ω ∧ ∀ u : ℝ≥0, sa ≤ u → u < sb → H' u ω = Hc ω u) →
    (∃ (N' : ℕ) (B : Fin N' → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N') (xQ : Fin N' → Fin 3 → ℤ),
      M8.IsInsertionBoxes Λ c₁ C₁ (heightLength (1 - (sa : ℝ)) 0) B assign xQ) →
  ∀ D : ℝ, 0 < D → D ≤ 15 * ℓin ^ ((Cm : ℝ) + 3) →
    P {ω | ∃ t : ℝ, (sa : ℝ) < t ∧ t < sb ∧ RL ω t ∧
      ¬ IntervalConcl (walkMatrix c Λ) (cellAverage 𝒢) ℓin (kCorr ℓ ℓin) ⟨E, η⟩ sa t s' (Hc ω sa) (Hc ω t)} ≤
      ENNReal.ofReal (ε / D)

end QD.M8Distances
