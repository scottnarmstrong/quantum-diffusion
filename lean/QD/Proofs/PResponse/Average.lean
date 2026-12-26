module

public import QD.Proofs.PResponse.Needs
public import QD.Lib.SectionAverage
public import QD.Lib.BrownianCubeInput

/-!
# Proposition 17.1, Step 1: averaging the sectionwise failure bounds over the random field (proof of Proposition 17.1)

"Conditionally on `c`, the sum of the failure probabilities is at most `Cr^kn^{-D_0}`. Given the input at `s_J`, the later
increments are fresh, and on the initial event Proposition 11.1 applies to this list with conditional failure at most
`exp(-J^{0.00002})`."

`QD.Induction.Stmt` and `QD.Propagation.Stmt` bound probabilities for a fixed field `c`. With the random field `cr` of law `μ`
(elliptic almost surely), the bound passes to `cr` by `QD.Lib.SectionAverage` once the bad set is null measurable in the inputs.

* `prob_bad_le_of_law`: a sectionwise bound at every elliptic field gives the bound for `cr`, for any variable `Y` whose joint law
  with `cr` is `μ ⊗ ν`.
* `prob_not_mem_one_le`: the one-time form (`Y = W(s)/√s`, inputs `Input M`, law `inputLaw μ`), stated with `hermitianBM`.
* `prob_mem_two_le`: the two-time form (`Y = (W(s₁)/√s₁, (W(s₂) - W(s₁))/√(s₂ - s₁))`, law `inputLaw₂ μ`), stated with
  `hermitianBM` at `s₁` and `s₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.PResponse

/-- **Averaging over the field**: a bound at every elliptic field passes to the random field `X` of law `μ`. -/
theorem prob_bad_le_of_law {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [SFinite ν] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hlaw : P.map (fun ω => (X ω, Y ω)) = μ.prod ν)
    {B : Set (α × β)} (hB : NullMeasurableSet B (μ.prod ν)) {A : Set α} (hA : ∀ᵐ c ∂μ, c ∈ A) {ε : ℝ≥0∞}
    (hsec : ∀ c ∈ A, P {ω | (c, Y ω) ∈ B} ≤ ε) : P {ω | (X ω, Y ω) ∈ B} ≤ ε := by
  have hXY : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.prodMk hY
  have hYlaw : P.map Y = ν := by
    have h : (P.map (fun ω => (X ω, Y ω))).map Prod.snd = (μ.prod ν).map Prod.snd := by rw [hlaw]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY, Measure.map_snd_prod, measure_univ,
      one_smul] at h
    exact h
  exact QD.Lib.SectionAverage.measure_preimage_le_of_sections hXY hY hlaw hYlaw hB (hA.mono fun c hc => hsec c hc)

variable {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {cr : Ω → Cond} {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}

/-- **One time** (`QD.Induction.Stmt` averaged over the field): if the good set is null measurable in the inputs at `s` and
fails with probability at most `ε` at every elliptic field, it fails with probability at most `ε` at the random field. -/
theorem prob_not_mem_one_le (hμ : IsAdmissibleLaw μ cstar Rdep) (hW : IsBrownianFamily P ℱ W) (hcr : Measurable[ℱ 0] cr)
    (hlaw : P.map cr = μ) (Λ : Finset Site) {s : ℝ≥0} (hs : 0 < s)
    (Good : Cond → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hmeas : NullMeasurableSet {ω : Input M | Good ω.1 (cubeInputOf ω.1 ω.2 Λ s)} (inputLaw μ)) {ε : ℝ≥0∞}
    (hsec : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      P {ω | ¬ Good c (hermitianBM (walkMatrix c Λ) W s ω)} ≤ ε) :
    P {ω | ¬ Good (cr ω) (hermitianBM (walkMatrix (cr ω) Λ) W s ω)} ≤ ε := by
  have : IsProbabilityMeasure μ := hμ.1
  have hY := (QD.Lib.BrownianIncrementLaw.hasLaw_std_val (ι := LatticeDirection M) hW hs.ne').aemeasurable
  have hX : AEMeasurable cr P := (hcr.mono (ℱ.le 0) le_rfl).aemeasurable
  have h := prob_bad_le_of_law (B := {ω : Input M | Good ω.1 (cubeInputOf ω.1 ω.2 Λ s)}ᶜ) hX hY
    (QD.Lib.BrownianIncrementLaw.map_pair_std hW hs.ne' hcr hlaw) hmeas.compl hμ.2.2.2.2.2.2 (ε := ε)
    (fun c hc => by
      refine le_of_eq_of_le (congrArg P ?_) (hsec c hc.1 hc.2)
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rw [QD.Lib.BrownianCubeInput.hermitianBM_eq_cubeInputOf_std c Λ W hs ω])
  refine le_of_eq_of_le (congrArg P ?_) h
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
  rw [QD.Lib.BrownianCubeInput.hermitianBM_eq_cubeInputOf_std (cr ω) Λ W hs ω]

/-- **Two times** (`QD.Propagation.Stmt` averaged over the field): a bad set, null measurable in the inputs at `s₁` and the
increments on `[s₁, s₂]`, of probability at most `ε` at every elliptic field, has probability at most `ε` at the random field. -/
theorem prob_mem_two_le (hμ : IsAdmissibleLaw μ cstar Rdep) (hW : IsBrownianFamily P ℱ W) (hcr : Measurable[ℱ 0] cr)
    (hlaw : P.map cr = μ) (Λ : Finset Site) {s₁ s₂ : ℝ≥0} (h₀ : 0 < s₁) (h : s₁ < s₂)
    (Bad : Cond → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop)
    (hmeas : NullMeasurableSet {ω : Input₂ M | Bad ω.1 (cubeInputOf ω.1 ω.2.1 Λ s₁)
      (cubeInputOf ω.1 ω.2.1 Λ s₁ + cubeInputOf ω.1 ω.2.2 Λ ((s₂ : ℝ) - s₁))} (inputLaw₂ μ)) {ε : ℝ≥0∞}
    (hsec : ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      P {ω | Bad c (hermitianBM (walkMatrix c Λ) W s₁ ω) (hermitianBM (walkMatrix c Λ) W s₂ ω)} ≤ ε) :
    P {ω | Bad (cr ω) (hermitianBM (walkMatrix (cr ω) Λ) W s₁ ω) (hermitianBM (walkMatrix (cr ω) Λ) W s₂ ω)} ≤ ε := by
  have : IsProbabilityMeasure μ := hμ.1
  have hY₁ := (QD.Lib.BrownianIncrementLaw.hasLaw_std_val (ι := LatticeDirection M) hW h₀.ne').aemeasurable
  have hY₂ := (QD.Lib.BrownianIncrementLaw.hasLaw_std_incr (ι := LatticeDirection M) hW h).aemeasurable
  have hX : AEMeasurable cr P := (hcr.mono (ℱ.le 0) le_rfl).aemeasurable
  have e : ∀ (c : Cond) (ω : Ω), (hermitianBM (walkMatrix c Λ) W s₁ ω, hermitianBM (walkMatrix c Λ) W s₂ ω) =
      (cubeInputOf c (fun ι => W ι s₁ ω / √(s₁ : ℝ)) Λ s₁, cubeInputOf c (fun ι => W ι s₁ ω / √(s₁ : ℝ)) Λ s₁ +
        cubeInputOf c (fun ι => (W ι s₂ ω - W ι s₁ ω) / √((s₂ : ℝ) - s₁)) Λ ((s₂ : ℝ) - s₁)) := fun c ω => by
    rw [QD.Lib.BrownianCubeInput.hermitianBM_eq_cubeInputOf_std c Λ W h₀ ω,
      QD.Lib.BrownianCubeInput.hermitianBM_eq_cubeInputOf_add c Λ W h₀ h ω]
  have hb := prob_bad_le_of_law hX (hY₁.prodMk hY₂) (QD.Lib.BrownianIncrementLaw.map_triple_std hW h₀ h hcr hlaw) hmeas
    hμ.2.2.2.2.2.2 (ε := ε) (fun c hc => by
      refine le_of_eq_of_le (congrArg P ?_) (hsec c hc.1 hc.2)
      ext ω
      simp only [Set.mem_ofPred_eq]
      have := e c ω
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2])
  refine le_of_eq_of_le (congrArg P ?_) hb
  ext ω
  simp only [Set.mem_ofPred_eq]
  have := e (cr ω) ω
  rw [Prod.mk.injEq] at this
  rw [this.1, this.2]

end QD.PResponse
