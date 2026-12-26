module

public import QD.Proofs.M12Mass.Field
public import QD.Lib.InputInvariance
public import QD.Lib.M11CorrectorFields.Setup

/-!
# Lemma 17.5: integration over the conductances, and the transfer to an arbitrary probability space

proof of Lemma 17.5 ("By (C1) and the conditional law (H), the expectation of the boundary trace is the same at
every site").
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral
open scoped Matrix NNReal ENNReal

namespace QD.M12Mass

open QD.Lib.BrownianIncrementLaw QD.Lib.LatticeNoise QD.Lib.ResolventLimit

variable {M : ℕ}

/-- The normalized boundary trace as a function of the inputs. -/
noncomputable def bField (E : ℝ) (p : Input M) : ℝ := bT E (noiseMatrix p.1 p.2)

lemma measurable_bField (E : ℝ) : Measurable (bField (M := M) E) :=
  (measurable_bT E).comp measurable_noiseMatrix

/-- The average over the sites of the boundary traces has the mean of the trace at the origin, divided by `v_*(E)`. -/
lemma integral_avgField {μ : Measure Cond} [IsProbabilityMeasure μ] (hμ : IsStationary μ) {Λ : Finset Site}
    {T : Finset Λ} (hT : T.Nonempty) {E : ℝ} (hb : Integrable (bField (M := M) E) (inputLaw μ)) :
    Integrable (avgField (M := M) T E) (inputLaw μ) ∧
      ∫ p, avgField T E p ∂(inputLaw (M := M) μ) = (∫ p, bField E p ∂(inputLaw (M := M) μ)) / vStarReal E := by
  have hmp : ∀ y : Site, MeasurePreserving (inputShift (M := M) y) (inputLaw μ) (inputLaw μ) := fun y =>
    ⟨QD.Lib.InputShift.measurable_inputShift y, QD.Lib.InputInvariance.map_inputShift hμ y⟩
  have hi : ∀ y : Site, Integrable (fun p : Input M => bField E (inputShift y p)) (inputLaw μ) := fun y =>
    (hmp y).integrable_comp_of_integrable hb
  have he : ∀ y : Site, ∫ p, bField E (inputShift y p) ∂(inputLaw (M := M) μ) = ∫ p, bField E p ∂(inputLaw (M := M) μ) := by
    intro y
    have k := integral_map (μ := inputLaw (M := M) μ) (QD.Lib.InputShift.measurable_inputShift y).aemeasurable
      (f := bField E) (measurable_bField E).aestronglyMeasurable
    rw [(hmp y).map_eq] at k
    exact k.symm
  have hs : Integrable (fun p : Input M => ∑ y ∈ T, bField E (inputShift y.1 p) / vStarReal E) (inputLaw μ) :=
    integrable_finsetSum _ fun y _ => (hi y.1).div_const _
  have e : avgField (M := M) T E = fun p => (∑ y ∈ T, bField E (inputShift y.1 p) / vStarReal E) / T.card := rfl
  rw [e]
  refine ⟨hs.div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun y _ => (hi y.1).div_const _]
  simp only [integral_div, he]
  have hN : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hT)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

/-- **Integration over the conductances** of the estimate at each field. -/
lemma integrate_fields {μ : Measure Cond} [IsProbabilityMeasure μ] (hμ : IsStationary μ) {Λ : Finset Site}
    {T : Finset Λ} (hT : T.Nonempty) {sol : UpperSolMap M} {E J K Cm : ℝ}
    (hint : Integrable (fun ω => auxMass sol E J ω 0) (inputLaw μ))
    (hfield : ∀ᵐ c ∂μ, Integrable (fun w => auxMass sol E J (c, w) 0) (stdGauss (LatticeDirection M)) →
      (∫⁻ w, ENNReal.ofReal (bField E (c, w) ^ 2) ∂(stdGauss (LatticeDirection M)) ≤ ENNReal.ofReal Cm) ∧
      Integrable (fun w => avgField T E (c, w)) (stdGauss (LatticeDirection M)) ∧
      |(∫ w, auxMass sol E J (c, w) 0 ∂(stdGauss (LatticeDirection M))) -
          ∫ w, avgField T E (c, w) ∂(stdGauss (LatticeDirection M))| ≤ K) :
    Integrable (bField (M := M) E) (inputLaw μ) ∧
      |massJ (inputLaw μ) sol E J - (∫ p, bField E p ∂(inputLaw (M := M) μ)) / vStarReal E| ≤ K := by
  have hL : (inputLaw μ : Measure (Input M)) = μ.prod (stdGauss (LatticeDirection M)) := rfl
  have hint' : Integrable (fun ω => auxMass sol E J ω 0) (μ.prod (stdGauss (LatticeDirection M))) := hint
  have hae := hfield.and hint'.prod_right_ae
  have hsq : ∫⁻ p, ENNReal.ofReal (bField E p ^ 2) ∂(inputLaw (M := M) μ) ≤ ENNReal.ofReal Cm := by
    rw [hL, lintegral_prod (fun p => ENNReal.ofReal (bField E p ^ 2))
      (((measurable_bField E).pow_const 2).ennreal_ofReal).aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal Cm) ?_).trans_eq ?_
    · filter_upwards [hae] with c hc
      exact (hc.1 hc.2).1
    · rw [lintegral_const, measure_univ, mul_one]
  have : IsProbabilityMeasure (inputLaw μ : Measure (Input M)) := by
    rw [hL]
    infer_instance
  have hb2 : Integrable (fun p : Input M => bField E p ^ 2) (inputLaw μ) :=
    (lintegral_ofReal_ne_top_iff_integrable ((measurable_bField E).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => sq_nonneg _)).1 (hsq.trans_lt ENNReal.ofReal_lt_top).ne
  have hb : Integrable (bField (M := M) E) (inputLaw μ) := by
    refine (hb2.add (integrable_const 1)).mono' (measurable_bField E).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have := sq_nonneg (|bField E p| - 1)
    rw [sub_sq, sq_abs] at this
    nlinarith [abs_nonneg (bField E p)]
  refine ⟨hb, ?_⟩
  obtain ⟨hA, eA⟩ := integral_avgField hμ hT hb
  have hA' : Integrable (avgField (M := M) T E) (μ.prod (stdGauss (LatticeDirection M))) := hA
  rw [← eA, massJ, hL, integral_prod _ hint', integral_prod _ hA',
    ← integral_sub hint'.integral_prod_left hA'.integral_prod_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const K) ?_).trans_eq ?_
  · filter_upwards [hae] with c hc
    rw [Real.norm_eq_abs]
    exact (hc.1 hc.2).2.2
  · rw [integral_const, probReal_univ, one_smul]

/-- **The boundary trace on an arbitrary probability space** carrying `(c, H)`: its expectation is that of the inputs. -/
lemma transfer {μ : Measure Cond} [IsProbabilityMeasure μ] (hM : 0 < M) {E : ℝ}
    (hgood : ∀ᵐ c ∂μ, ∀ᵐ w ∂(stdGauss (LatticeDirection M)), QD.Lib.ResolventLimit.Good (noiseMatrix c w))
    (hb : Integrable (bField (M := M) E) (inputLaw μ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond}
    {H : Ω → Mat M} (hPc : P.map c = μ) (hH : IsConditionalHamiltonian M P c H)
    {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : ∀ᵐ ω ∂P, IsBorelCalculus (hamOp (H ω)).closure (Φ ω))
    {Bf : Ω → Matrix (Fin M) (Fin M) ℂ} (hBf : ∀ᵐ ω ∂P, IsBoundaryBlock (Φ ω) E 0 0 (Bf ω)) :
    Integrable (fun ω => (matImPart (Bf ω)).trace.re) P ∧
      ∫ ω, (matImPart (Bf ω)).trace.re ∂P = M * ∫ p, bField E p ∂(inputLaw (M := M) μ) := by
  have hmix : P.map H = (inputLaw μ : Measure (Input M)).map fun p => noiseMatrix p.1 p.2 := by
    rw [map_eq_mixture hH, hPc]
    rfl
  have hn : Measurable fun p : Input M => noiseMatrix p.1 p.2 := measurable_noiseMatrix
  have hg : ∀ᵐ p ∂(inputLaw (M := M) μ), QD.Lib.ResolventLimit.Good (noiseMatrix p.1 p.2) :=
    (Measure.ae_prod_iff_ae_ae (p := fun p : Input M => QD.Lib.ResolventLimit.Good (noiseMatrix p.1 p.2)) (measurableSet_good.preimage hn)).2 hgood
  have hgP : ∀ᵐ ω ∂P, QD.Lib.ResolventLimit.Good (H ω) := by
    refine ae_of_ae_map (p := fun h => QD.Lib.ResolventLimit.Good h) hH.2.1.aemeasurable ?_
    rw [hmix]
    exact (ae_map_iff hn.aemeasurable measurableSet_good).2 hg
  have hbm : Integrable (bT (M := M) E) (P.map H) := by
    rw [hmix]
    exact (integrable_map_measure (measurable_bT E).aestronglyMeasurable hn.aemeasurable).2 hb
  have hbH : Integrable (fun ω => bT E (H ω)) P :=
    (integrable_map_measure (measurable_bT E).aestronglyMeasurable hH.2.1.aemeasurable).1 hbm
  have e : (fun ω => (matImPart (Bf ω)).trace.re) =ᵐ[P] fun ω => M * bT E (H ω) := by
    filter_upwards [hgP, hΦ, hBf] with ω g h1 h2
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [re_trace_matImPart, bT, bdry_eq g h1 h2, mul_div_cancel₀ _ hM']
  refine ⟨(hbH.const_mul (M : ℝ)).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_const_mul,
    ← integral_map hH.2.1.aemeasurable (measurable_bT E).aestronglyMeasurable, hmix,
    integral_map hn.aemeasurable (measurable_bT E).aestronglyMeasurable]
  rfl

end QD.M12Mass
