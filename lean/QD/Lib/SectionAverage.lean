module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Library: integrating sectionwise outer bounds over a product law

If `(X, Y)` has the law `μ ⊗ ν`, `Y` has the law `ν`, the set `B` is null measurable for `μ ⊗ ν`, and for `μ`-almost every `c`
the outer probability that `(c, Y) ∈ B` is at most `ε`, then the outer probability that `(X, Y) ∈ B` is at most `ε`
(`measure_preimage_le_of_sections`). Used with `X` the random field and `Y` the standardized Brownian values, so that failure
bounds for a deterministic field give the bounds for the random field (proof of Proposition 17.1,
proof of Proposition 16.3). `measure_not_mem_le_of_sections` is the form for the complement of a good set, with the
sectionwise bound on a set of fields of full measure.

Written for Proposition 17.1; also the integration step of Proposition 16.3.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace QD.Lib.SectionAverage

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- **Averaging sectionwise outer bounds** over the first coordinate of a product law. -/
theorem measure_preimage_le_of_sections {μ : Measure α} {ν : Measure β} [SFinite ν] [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : Ω → α} {Y : Ω → β} (hXY : AEMeasurable (fun ω => (X ω, Y ω)) P) (hY : AEMeasurable Y P)
    (hlaw : P.map (fun ω => (X ω, Y ω)) = μ.prod ν) (hYlaw : P.map Y = ν) {B : Set (α × β)}
    (hB : NullMeasurableSet B (μ.prod ν)) {ε : ℝ≥0∞} (hsec : ∀ᵐ c ∂μ, P (Y ⁻¹' {y | (c, y) ∈ B}) ≤ ε) :
    P ((fun ω => (X ω, Y ω)) ⁻¹' B) ≤ ε := by
  obtain ⟨B₀, hB₀B, hB₀, hae⟩ := hB.exists_measurable_subset_ae_eq
  have hae' : B₀ =ᵐ[P.map (fun ω => (X ω, Y ω))] B := by rw [hlaw]; exact hae
  have hpre : (fun ω => (X ω, Y ω)) ⁻¹' B₀ =ᵐ[P] (fun ω => (X ω, Y ω)) ⁻¹' B :=
    (Measure.tendsto_ae_map hXY).eventually hae'
  rw [← measure_congr hpre, ← Measure.map_apply₀ hXY hB₀.nullMeasurableSet, hlaw, Measure.prod_apply hB₀]
  calc ∫⁻ c, ν (Prod.mk c ⁻¹' B₀) ∂μ ≤ ∫⁻ _, ε ∂μ := by
        refine lintegral_mono_ae (hsec.mono fun c hc => ?_)
        rw [← hYlaw, Measure.map_apply₀ hY (measurable_prodMk_left hB₀).nullMeasurableSet]
        exact (measure_mono (μ := P) (s := Y ⁻¹' (Prod.mk c ⁻¹' B₀)) fun ω hω => hB₀B hω).trans hc
    _ = ε := by rw [lintegral_const, measure_univ, mul_one]

/-- **Averaging sectionwise failure bounds** of a null measurable good set `G`, the bound holding at every field of a set
`A` of full measure. -/
theorem measure_not_mem_le_of_sections {μ : Measure α} {ν : Measure β} [SFinite ν] [IsProbabilityMeasure μ]
    {P : Measure Ω} {X : Ω → α} {Y : Ω → β} (hXY : AEMeasurable (fun ω => (X ω, Y ω)) P) (hY : AEMeasurable Y P)
    (hlaw : P.map (fun ω => (X ω, Y ω)) = μ.prod ν) (hYlaw : P.map Y = ν) {G : Set (α × β)}
    (hG : NullMeasurableSet G (μ.prod ν)) {A : Set α} (hA : ∀ᵐ c ∂μ, c ∈ A) {ε : ℝ≥0∞}
    (hsec : ∀ c ∈ A, P {ω | (c, Y ω) ∉ G} ≤ ε) :
    P {ω | (X ω, Y ω) ∉ G} ≤ ε :=
  measure_preimage_le_of_sections hXY hY hlaw hYlaw hG.compl (hA.mono fun c hc => hsec c hc)

end QD.Lib.SectionAverage
