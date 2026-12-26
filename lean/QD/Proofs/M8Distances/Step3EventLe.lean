module

public import QD.Proofs.M8Distances.Step3Tails

/-!
# Lemma 13.8, Step 3, Step 3: the probability of the event from the four failure sets at the stop

`event_le_of_tails`: in a `StopSet` on `[s_a, σ]` (with `σ`, `H'`, `g` of `exists_stopSet`), off a null set `N` on which every
reached left side `t ∈ (s_a, s_b)` has `t ≤ σ` and the input equal to the comparison path `Hc` on `[s_a, s_b)`, the samples
with such a `t` failing `IntervalConcl` have probability at most the sum of the probabilities of the block failure set, the two
continued-pair failure sets and the `C°` failure set of `event_subset_fail` (bounded by `StopSet.block_le`,
`StopSet.cont_le`, and `StopSet.circ_le` or the localized tail).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

/-- **The event from the four failure sets**. See the module docstring. -/
theorem event_le_of_tails (hstab : QD.Stability.Stmt) (hSums : QD.M1Sums.Stmt) (hCont : QD.Continuation.Stmt)
    (hW : QD.WardPairClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b)
    (hb : b < 2) :
    ∃ C Cf R₀ : ℝ, 0 < C ∧ 1 ≤ Cf ∧ 0 < R₀ ∧ ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ M : ℕ, 0 < M →
    ∀ (n qs : ℕ) (L μ : ℝ), μ ≤ R₀ →
    ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (Hc : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ} (N : Set Ω)
      (RL : Ω → ℝ → Prop) (sa sb s₁ : ℝ≥0) (s' : ℝ), StopSet P ℱ W c 𝒢 n qs L μ E η sa σ H' g → P N = 0 →
      (sb : ℝ) ≤ 1 → s' ≤ 1 → (s₁ : ℝ) = min s' sb →
      (∀ ω, ω ∉ N → ∀ t : ℝ, (sa : ℝ) < t → t < sb → RL ω t →
        t ≤ σ ω ∧ ∀ u : ℝ≥0, sa ≤ u → u < sb → H' u ω = Hc ω u) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let z : ℂ := ⟨E, η⟩
    let Δ := specGap z (conj z)
    let vs := vStarPair (scStieltjes z) (scStieltjes (conj z))
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u ω => shiftedResolvent (H' u ω) S u z (g u ω)
    ∀ ℓin Kc δ βY βC T h₀ : ℝ, δ = ℓin ^ (-0.02 : ℝ) / (2 * Kc) → 0 ≤ δ → 0 ≤ βY → 0 ≤ βC →
      (1 + C) * δ + βY + βC ≤ T → βY ≤ T → Cf * T = ℓin ^ (-0.014 : ℝ) / Kc → 0 < h₀ →
      h₀ ≤ heightLength (1 - s₁) η → ∀ z' : ℂ, z' = z → ∀ x₁ x₂ x₃ x₄ : ℝ≥0∞,
    P (⋃ x : Λ, ⋃ y : Λ, {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) sb ∧
        δ < matOpNorm (block (G t₂ ω - G t₁ ω) x y)}) ≤ x₁ →
    P {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
        βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)ᴴ) -
          continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω)ᴴ)))} ≤ x₂ →
    P {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s₁ ∧
        βY < matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (continuation S (s₁ - t₂) (twoRes (G t₂ ω) (G t₂ ω)) -
          continuation S (s₁ - t₁) (twoRes (G t₁ ω) (G t₁ ω))))} ≤ x₃ →
    P {ω | ∃ t : ℝ≥0, sa ≤ t ∧ t ≤ min (σ ω) s₁ ∧ ENNReal.ofReal βC < relNorm (energyForm S (1 - s₁) η)
        (Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S t s₁ (G t ω) (G t ω)ᴴ)) -
          Matrix.of (M7.centredCircMap S 𝒬 (1 - s₁) Δ vs (M7.contPoint S sa s₁ (G sa ω) (G sa ω)ᴴ)))} ≤ x₄ →
    P {ω | ∃ t : ℝ, (sa : ℝ) < t ∧ t < sb ∧ RL ω t ∧ ¬ IntervalConcl S 𝒬 ℓin Kc z' sa t s' (Hc ω sa) (Hc ω t)} ≤
      x₁ + x₂ + x₃ + x₄ := by
  obtain ⟨C, Cf, R₀, hC, hCf, hR₀, hmain⟩ := event_subset_fail hstab hSums hCont hW hc0 hc1 ha hab hb
  refine ⟨C, Cf, R₀, hC, hCf, hR₀, ?_⟩
  intro Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM n qs L μ hμ Ω mΩ P ℱ W Hc σ H' g N RL sa sb s₁ s' hS hN hsb1 hs'1 hs₁
    hle S 𝒬 z Δ vs G ℓin Kc δ βY βC T h₀ hδe hδ hβY hβC hT hYT hCfT hh₀ hh z' hz' x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄
  have hsub := hmain Λ hΛ c hc hdeg 𝒢 E η hE hη hη1 M hM n L (M8.radius L) μ hμ Hc H' g σ N RL sa sb s₁ s' hsb1 hs'1
    hs₁ hS.herm hle (fun t ω h1 h2 => ⟨(hS.live t ω h1 h2).1, (hS.live t ω h1 h2).2.2.1⟩) ℓin Kc δ βY βC T h₀ hδe hδ
    hβY hβC hT hYT hCfT hh₀ hh z' hz'
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hN, zero_add, add_assoc, add_assoc]
  refine (measure_union_le _ _).trans (add_le_add h₁ ?_)
  refine (measure_union_le _ _).trans (add_le_add h₂ ?_)
  exact (measure_union_le _ _).trans (add_le_add h₃ h₄)

end QD.M8Distances
