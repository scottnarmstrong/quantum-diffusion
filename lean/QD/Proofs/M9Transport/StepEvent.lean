module

public import QD.Proofs.M9Transport.ChainDet

/-!
# Lemma 14.8: the exception of one step

"The exceptions are … `e^{-3Θ} + e^{-4Θ}` per step." The step event `StepGood` fails only if the comparison of Step 2 fails
or the decomposition of Lemma 14.7 fails; `step_event` adds the two probabilities (outer measures, no measurability).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M9Transport

variable {M : ℕ}

/-- **The exception of one step**: the sum of the exceptions of the comparison and of the decomposition, with the real
rank bound `R` of Lemma 14.7 rounded down. -/
theorem step_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Hs : Ω → ∀ Λ' : Finset (Fin 3 → ℤ), Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ) {Q Λs Λb : Finset (Fin 3 → ℤ)}
    (h : Λs ⊆ Λb) (z z' : ℂ) {θ θ' ε ε₀ R R₀ p₁ p₂ : ℝ} (hθ : θ' ≤ θ) (hε : ε₀ ≤ ε) (hR : R₀ ≤ R) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂)
    (hcmp : P {ω | ¬ ‖orbProjSet M Q * (matResolvent (Hs ω Λb) z - push h (matResolvent (Hs ω Λs) z)) *
      orbProjSet M Q‖ ≤ θ'} ≤ ENNReal.ofReal p₁)
    (hdec : P {ω | ¬ ∃ Y₁ Y₂ : Matrix (Λb × Fin M) (Λb × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
      (Y₂.rank : ℝ) ≤ R₀ ∧ matOpNorm Y₁ ≤ ε₀ ∧
      orbProjSet M Q * (matImPart (matResolvent (Hs ω Λb) z') - matImPart (matResolvent (Hs ω Λb) z)) *
        orbProjSet M Q = Y₁ + Y₂} ≤ ENNReal.ofReal p₂) :
    P {ω | ¬ StepGood (Hs ω) Q Λs Λb h z z' θ ε ⌊R⌋₊} ≤ ENNReal.ofReal (p₁ + p₂) := by
  have hsub : {ω | ¬ StepGood (Hs ω) Q Λs Λb h z z' θ ε ⌊R⌋₊} ⊆
      {ω | ¬ ‖orbProjSet M Q * (matResolvent (Hs ω Λb) z - push h (matResolvent (Hs ω Λs) z)) *
        orbProjSet M Q‖ ≤ θ'} ∪
      {ω | ¬ ∃ Y₁ Y₂ : Matrix (Λb × Fin M) (Λb × Fin M) ℂ, Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
        (Y₂.rank : ℝ) ≤ R₀ ∧ matOpNorm Y₁ ≤ ε₀ ∧
        orbProjSet M Q * (matImPart (matResolvent (Hs ω Λb) z') - matImPart (matResolvent (Hs ω Λb) z)) *
          orbProjSet M Q = Y₁ + Y₂} := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    obtain ⟨h1, Y₁, Y₂, hY₁, hY₂, hr, hε', hdec⟩ := hno
    exact hω ⟨h1.trans hθ, Y₁, Y₂, hY₁, hY₂, Nat.le_floor (hr.trans hR), hε'.trans hε, hdec⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add hp₁ hp₂]
  exact add_le_add hcmp hdec

end QD.M9Transport
