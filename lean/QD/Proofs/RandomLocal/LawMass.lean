module

public import QD.Lib.RandomTwo.ClauseTwo
public import QD.Lib.RandomTwo.Choices
public import QD.Lib.RandomTwo.FourthStep
public import QD.Defs.M16.Spread
public import UnboundedSpectral.Statements.BorelCalculusMeasures

/-!
# Theorem 3: the laws `π_t` and `Π_t` are probability measures

Source: ("Then `Z_H > 0`, and the measure `Z_H⁻¹ χ²((λ-E)/δ) μ_ψ(dλ)` is a probability
measure on `[E-δ, E+δ]`"). By unitarity `‖φ_t‖² = Z_H`, so `π_t` has mass one; by `‖χ((H-E)/δ)ψ‖² = ∫ χ²((s-E)/δ) dμ_ψ`
(`BorelCalculusMeasures`), so has the mixture `Π_t`. Calculi agreeing on bounded Borel functions give the same `Z_H`, `φ_t`,
`π_t` and `Π_t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral

namespace QD.RandomLocal

open QD.Lib.RandomTwo

variable {M : ℕ}

theorem exists_bound_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, ∀ E δ s, ‖filterFn χ E δ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hc
  exact ⟨C, fun E δ s => by rw [filterFn, Complex.norm_real]; exact hC _⟩

theorem calc_filterFn_congr {Φ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (E δ : ℝ) : Φ (filterFn χ E δ) = Ψ (filterFn χ E δ) := by
  obtain ⟨C, hC⟩ := exists_bound_filterFn hχ hc
  exact h _ (measurable_filterFn hχ E δ) ⟨C, hC E δ⟩

theorem filterMass_congr {Φ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (E δ : ℝ) (ψ : Hil M) : filterMass Φ χ E δ ψ = filterMass Ψ χ E δ ψ := by
  rw [filterMass, filterMass, calc_filterFn_congr h hχ hc]

theorem filteredState_congr {Φ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (E δ r t : ℝ) (ψ : Hil M) :
    filteredState Φ χ E δ r t ψ = filteredState Ψ χ E δ r t ψ := by
  rw [filteredState, filteredState, calc_filterFn_congr h hχ hc, evol_congr h]

theorem positionLaw_congr {Φ Ψ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (E δ r t : ℝ) (ψ : Hil M) :
    positionLaw Φ χ E δ r t ψ = positionLaw Ψ χ E δ r t ψ := by
  rw [positionLaw, positionLaw, filterMass_congr h hχ hc, filteredState_congr h hχ hc]

/-- Unitarity: `‖φ_t‖ = ‖χ((H-E)/δ)ψ‖`. -/
theorem norm_filteredState (hUni : UnitaryGroup.Stmt) {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus T Φ) (χ : ℝ → ℝ) (E δ r t : ℝ) (ψ : Hil M) :
    ‖filteredState Φ χ E δ r t ψ‖ = ‖Φ (filterFn χ E δ) ψ‖ := by
  rw [filteredState]
  exact ContinuousLinearMap.norm_map_of_mem_unitary ((hUni _ T Φ hΦ).1 _) _

/-- `π_t` is a probability measure when `Z_H > 0`. -/
theorem isProbabilityMeasure_positionLaw (hUni : UnitaryGroup.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} {E δ r t : ℝ} {ψ : Hil M}
    (hZ : 0 < filterMass Φ χ E δ ψ) : IsProbabilityMeasure (positionLaw Φ χ E δ r t ψ) := by
  constructor
  rw [positionLaw, Measure.smul_apply, posMeasure_univ, norm_filteredState hUni hΦ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

/-- Every vector has a spectral measure for a Borel calculus. -/
theorem exists_spectralMeasure (hMeas : BorelCalculusMeasures.Stmt) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus T Φ)
    (ψ : E) : ∃ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ := by
  obtain ⟨μ, hμ, -⟩ := hΦ.2 ψ
  exact ⟨μ, ((hMeas E T Φ hΦ).2.2.1 ψ μ).2 hμ⟩

theorem norm_sq_calc_eq (hMeas : BorelCalculusMeasures.Stmt) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus T Φ)
    {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) {ψ : E} {μ : Measure ℝ}
    (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) : ‖Φ f ψ‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ :=
  ((hMeas E T Φ hΦ).2.2.2 f hf hb ψ μ (((hMeas E T Φ hΦ).2.2.1 ψ μ).1 hμ)).2.1

theorem isFiniteMeasure_of_spectral {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : (ℝ → ℂ) → E →L[ℂ] E} {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) : IsFiniteMeasure μ :=
  ⟨by rw [hμ _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem filter_eq_zero {χ : ℝ → ℝ} (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {E δ s : ℝ} (hδ : 0 < δ)
    (hs : s ∉ Set.Icc (E - δ) (E + δ)) : χ ((s - E) / δ) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => hs ?_
  have h1 := hsupp h
  rw [Set.mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem lintegral_filter_eq {μ : Measure ℝ} {χ : ℝ → ℝ} (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {E δ : ℝ}
    (hδ : 0 < δ) :
    ∫⁻ s in Set.Icc (E - δ) (E + δ), ENNReal.ofReal (χ ((s - E) / δ) ^ 2) ∂μ =
      ∫⁻ s, ENNReal.ofReal (χ ((s - E) / δ) ^ 2) ∂μ := by
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Icc (E - δ) (E + δ)
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs, filter_eq_zero hsupp hδ hs]
    simp

/-- `Z_H = ∫ χ²((s-E)/δ) dμ_ψ`. -/
theorem ofReal_filterMass (hMeas : BorelCalculusMeasures.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) {E δ : ℝ} {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) :
    ENNReal.ofReal (filterMass Φ χ E δ ψ) = ∫⁻ s, ENNReal.ofReal (χ ((s - E) / δ) ^ 2) ∂μ := by
  have := isFiniteMeasure_of_spectral hμ
  obtain ⟨C, hC⟩ := exists_bound_filterFn hχ hc
  rw [filterMass, norm_sq_calc_eq hMeas hΦ (measurable_filterFn hχ E δ) ⟨C, hC E δ⟩ hμ,
    ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun s => ?_
    rw [filterFn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · refine Integrable.of_bound ((measurable_filterFn hχ E δ).norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC E δ s) 2
  · exact ae_of_all _ fun s => sq_nonneg _

theorem measurable_gaussianLaw (m : R3) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (c : ℝ) :
    Measurable fun s => gaussianLaw m (c • D s) := by
  have h1 : Measurable fun s : ℝ => (m, c • D s) := measurable_const.prodMk (hD.const_smul c)
  exact (measurable_multivariateGaussian (ι := Fin 3)).comp h1

/-- The mixture `Π_t` is a probability measure when `Z_H > 0`. -/
theorem isProbabilityMeasure_mixture (hMeas : BorelCalculusMeasures.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {E δ : ℝ} (hδ : 0 < δ) {ψ : Hil M}
    {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) (hZ : 0 < filterMass Φ χ E δ ψ)
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (x₀ : Site) (r t : ℝ) :
    IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ D r t) := by
  have hS : Measurable fun s => gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D s) :=
    measurable_gaussianLaw _ hD _
  have h1 : ∀ s, gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D s) Set.univ = 1 := fun s => by
    rw [gaussianLaw]; exact measure_univ
  constructor
  rw [mixtureComparison, Measure.smul_apply, Measure.bind_apply MeasurableSet.univ hS.aemeasurable]
  simp_rw [h1]
  rw [lintegral_const, one_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_filter_eq hsupp hδ, ← ofReal_filterMass hMeas hΦ hχ hc hμ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top

end QD.RandomLocal
