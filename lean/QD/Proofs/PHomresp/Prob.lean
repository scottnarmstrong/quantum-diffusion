module

public import QD.Proofs.PHomresp.Law

/-!
# Proposition 16.3: the probability of the bad event

`prob_bad_le`: if every sample of `ω` whose input `(c, W(s)/√s)` lies in the event `G_I` of Lemma 16.7 (bounded on every
section `c` with (C3)) and in the small event `G_S` of (16.31) (bounded under the law of the inputs), and whose field has
(C3), lies outside `Bad`, then `P(Bad) ≤ ε₁ + ε₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.PHomresp

variable {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- **The probability of the bad event.** -/
theorem prob_bad_le (hW : IsBrownianFamily P ℱ W) {μ : Measure Cond} {cr : Ω → Cond} (hcr : Measurable[ℱ 0] cr)
    (hlaw : P.map cr = μ) {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep) {s : ℝ≥0} (hs : s ≠ 0)
    {GI GS : Set (Input M)} (hGI : NullMeasurableSet GI (inputLaw μ)) {ε₁ ε₂ : ℝ≥0∞}
    (hI : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → P {ω | (c, wStd W s ω) ∉ GI} ≤ ε₁)
    (hS : (inputLaw μ : Measure (Input M)) GSᶜ ≤ ε₂) {Bad : Set Ω}
    (hBad : ∀ ω, (cr ω, wStd W s ω) ∈ GI → (cr ω, wStd W s ω) ∈ GS → (∀ x j, cstar ≤ cr ω x j) →
      (∀ x, (cr ω).degree x ≤ 1 / 2) → ω ∉ Bad) :
    P Bad ≤ ε₁ + ε₂ := by
  have hμP : IsProbabilityMeasure μ := hμ.1
  have hcr' : Measurable cr := hcr.mono (ℱ.le 0) le_rfl
  have hw : Measurable (wStd W s) := measurable_wStd hW s
  have hpair := map_pair_eq_inputLaw hW hs hcr hlaw
  have hpm : Measurable fun ω => (cr ω, wStd W s ω) := hcr'.prodMk hw
  let C3 : Set Cond := {c | (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2}
  have hsub : Bad ⊆ ({ω | (cr ω, wStd W s ω) ∉ GI} ∪ {ω | (cr ω, wStd W s ω) ∈ GSᶜ}) ∪ cr ⁻¹' C3ᶜ := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_or, not_not] at hn
    exact hBad ω hn.1.1 hn.1.2 hn.2.1 hn.2.2 hω
  have h1 : P {ω | (cr ω, wStd W s ω) ∉ GI} ≤ ε₁ :=
    prob_not_mem_le hcr' hw hpair (hasLaw_wStd hW hs).map_eq hGI (A := C3) hμ.2.2.2.2.2.2
      fun c hc => hI c hc.1 hc.2
  have h2 : P {ω | (cr ω, wStd W s ω) ∈ GSᶜ} ≤ ε₂ := by
    refine le_trans ?_ hS
    rw [← hpair]
    exact Measure.le_map_apply hpm.aemeasurable _
  have h3 : P (cr ⁻¹' C3ᶜ) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (Measure.le_map_apply hcr'.aemeasurable _).trans ?_
    rw [hlaw]
    have : ∀ᵐ c ∂μ, (∀ x : Site, ∀ j : Fin 3, cstar ≤ c x j) ∧ ∀ x : Site, c.degree x ≤ 1 / 2 := hμ.2.2.2.2.2.2
    rw [ae_iff] at this
    exact le_of_eq this
  calc P Bad ≤ P (({ω | (cr ω, wStd W s ω) ∉ GI} ∪ {ω | (cr ω, wStd W s ω) ∈ GSᶜ}) ∪ cr ⁻¹' C3ᶜ) := measure_mono hsub
    _ ≤ P ({ω | (cr ω, wStd W s ω) ∉ GI} ∪ {ω | (cr ω, wStd W s ω) ∈ GSᶜ}) + P (cr ⁻¹' C3ᶜ) := measure_union_le _ _
    _ ≤ P {ω | (cr ω, wStd W s ω) ∉ GI} + P {ω | (cr ω, wStd W s ω) ∈ GSᶜ} + 0 := by
      rw [h3]
      gcongr
      exact measure_union_le _ _
    _ ≤ ε₁ + ε₂ := by
      rw [add_zero]
      exact add_le_add h1 h2

end QD.PHomresp
