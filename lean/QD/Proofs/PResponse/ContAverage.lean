module

public import QD.Proofs.PResponse.Average

/-!
# Proposition 17.1, Step 1: the time-one failure averaged over the random field (proof of Proposition 17.1)

"Given the input at `s_J`, the later increments are fresh, and on the initial event Proposition 11.1 applies to this
list with conditional failure at most `exp(-J^{0.00002})`."

`prob_good_not_cont_le`: if `GoodAtLevel` at `s_J` (for the list `U`) gives an initial event `Init`, and at every elliptic field
`Init ∧ ¬ contClauses` has probability at most `ε` (`TimeOne.time_one`), then `GoodAtLevel ∧ ¬ contClauses` at the random field
has probability at most `ε`. The bad set is null measurable in `(c, w₁, w₂)`: `GoodAtLevel` by `Needs.goodMeasurable` (pulled back
along `(c, w₁, w₂) ↦ (c, w₁)`), `contClauses` by `Needs.contMeasurable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.PResponse

variable {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {cr : Ω → Cond} {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}

/-- The projection `(c, w₁, w₂) ↦ (c, w₁)` sends `inputLaw₂ μ` to `inputLaw μ`. -/
lemma measurePreserving_input₁ (hμ : IsProbabilityMeasure μ) :
    MeasurePreserving (fun ω : Input₂ M => ((ω.1, ω.2.1) : Input M)) (inputLaw₂ μ) (inputLaw μ) :=
  (MeasurePreserving.id μ).prod (measurePreserving_fst (μ := gaussDirs M) (ν := gaussDirs M))

/-- **`GoodAtLevel ∧ ¬ contClauses` averaged over the field** (proof of Proposition 17.1). -/
theorem prob_good_not_cont_le (hstab : QD.Stability.Stmt) (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hW : IsBrownianFamily P ℱ W) (hcr : Measurable[ℱ 0] cr) (hlaw : P.map cr = μ)
    {Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ} (hM : 0 < M) (hB : 1 < B) {j n : ℕ} {Λ : Finset Site} (hΛ : IsCubeOfSide Λ n)
    (hn : 1 ≤ n) (hJ : 18 ≤ lengthJ M B j) {E : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ} (hU : ∀ z ∈ U, 0 < z.im)
    {a e b : ℝ} {sJ : ℝ≥0} (hsJ : (sJ : ℝ) = timeOf (lengthJ M B j)) (hsJ0 : 0 < sJ) (hsJ1 : sJ < 1)
    (Init : Cond → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hinit : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ H,
      GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e H → Init c H) {ε : ℝ≥0∞}
    (hsec : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      P {ω | Init c (hermitianBM (walkMatrix c Λ) W sJ ω) ∧
        ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix c Λ) (sJ : ℝ) U b (hermitianBM (walkMatrix c Λ) W sJ ω)
          (hermitianBM (walkMatrix c Λ) W 1 ω)} ≤ ε) :
    P {ω | GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (cr ω) j E 𝒢 U a e (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) ∧
      ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix (cr ω) Λ) (sJ : ℝ) U b
        (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω) (hermitianBM (walkMatrix (cr ω) Λ) W 1 ω)} ≤ ε := by
  have : IsProbabilityMeasure μ := hμ.1
  have hgood := (goodMeasurable μ cstar Rdep hμ Cpr ν₀ Cemp q₀ B γ₃ CG M hM hB j n Λ hΛ hJ E 𝒢 U hU a e).preimage
    (measurePreserving_input₁ (M := M) hμ.1).quasiMeasurePreserving
  have h1s : (0 : ℝ) ≤ sJ := sJ.2
  have hs1 : (sJ : ℝ) ≤ 1 := by exact_mod_cast hsJ1.le
  have hcont := contMeasurable hstab hμ hM hn hΛ h1s hs1 U hU b
  have hmeas := hgood.inter hcont.compl
  have h := prob_mem_two_le hμ hW hcr hlaw Λ hsJ0 hsJ1
    (fun c H₀ H₁ => GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e H₀ ∧
      ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix c Λ) (sJ : ℝ) U b H₀ H₁) (ε := ε) ?_ ?_
  · exact h
  · rw [NNReal.coe_one]
    refine hmeas.congr (Filter.EventuallyEq.of_eq ?_)
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, hsJ]
  · intro c hc hdeg
    refine (measure_mono fun ω hω => ?_).trans (hsec c hc hdeg)
    exact ⟨hinit c hc hdeg _ hω.1, hω.2⟩

/-- **`¬ GoodAtLevel` averaged over the field** (`QD.Induction.Stmt` at the random field, proof of
Proposition 17.1). -/
theorem prob_not_good_le (hμ : IsAdmissibleLaw μ cstar Rdep) (hW : IsBrownianFamily P ℱ W) (hcr : Measurable[ℱ 0] cr)
    (hlaw : P.map cr = μ) {Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ} (hM : 0 < M) (hB : 1 < B) {j n : ℕ} {Λ : Finset Site}
    (hΛ : IsCubeOfSide Λ n) (hJ : 18 ≤ lengthJ M B j) {E : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ}
    (hU : ∀ z ∈ U, 0 < z.im) {a e : ℝ} {sJ : ℝ≥0} (hsJ : (sJ : ℝ) = timeOf (lengthJ M B j)) (hsJ0 : 0 < sJ)
    {ε : ℝ≥0∞}
    (hsec : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      P {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e (hermitianBM (walkMatrix c Λ) W sJ ω)} ≤ ε) :
    P {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG (cr ω) j E 𝒢 U a e
      (hermitianBM (walkMatrix (cr ω) Λ) W sJ ω)} ≤ ε :=
  prob_not_mem_one_le hμ hW hcr hlaw Λ hsJ0 (fun c H => GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e H)
    (by rw [hsJ]; exact goodMeasurable μ cstar Rdep hμ Cpr ν₀ Cemp q₀ B γ₃ CG M hM hB j n Λ hΛ hJ E 𝒢 U hU a e) hsec

end QD.PResponse
