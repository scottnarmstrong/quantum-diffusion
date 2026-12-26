module

public import QD.Lib.ResolventLimit
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Library: annealed integrals under assumption (H)

Under assumption (H) the integral of a function of `H` is the average over the law of `c` of its integrals against the
conditional laws `hamLaw M c`; an annealed bound follows from a bound for almost every conductance field.
Generalizes `annealed` of `QD.Proofs.IncrementsTime.Average`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Lib.AnnealedLaw

variable {M : ℕ}

/-- **The mixture formula** for the integral of a function of `H` under assumption (H). -/
lemma lintegral_comp_eq_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) {g : Mat M → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g (H w) ∂P = ∫⁻ cf, ∫⁻ A, g A ∂hamLaw M cf ∂(P.map c) := by
  rw [← lintegral_map hg hH.2.1, QD.Lib.ResolventLimit.map_eq_mixture hH,
    lintegral_map hg QD.Lib.LatticeNoise.measurable_noiseMatrix]
  rw [lintegral_prod (fun p : Cond × (LatticeDirection M → ℝ) => g (QD.Lib.LatticeNoise.noiseMatrix p.1 p.2))
    (hg.comp QD.Lib.LatticeNoise.measurable_noiseMatrix).aemeasurable]
  refine lintegral_congr fun cf => ?_
  rw [QD.Lib.LatticeNoise.hamLaw_eq_map_noise,
    lintegral_map hg (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf)]

/-- **The mixture formula for a measurable set of matrices**: `P(H ∈ S) = ∫ hamLaw M c (S) d(law of c)`. -/
lemma measure_preimage_eq_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) {S : Set (Mat M)} (hS : MeasurableSet S) :
    P (H ⁻¹' S) = ∫⁻ cf, hamLaw M cf S ∂(P.map c) := by
  have h := lintegral_comp_eq_mixture hH (measurable_one.indicator hS)
  simp only [lintegral_indicator_one hS] at h
  rw [← h, ← lintegral_indicator_one (hH.2.1 hS)]
  rfl

/-- **An annealed bound** from a bound for almost every conductance field. -/
lemma annealed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M} {μc : Measure Cond}
    [IsProbabilityMeasure μc] (hH : IsConditionalHamiltonian M P c H) (hc : P.map c = μc) {g : Mat M → ℝ≥0∞}
    (hg : Measurable g) {B : ℝ≥0∞} (h : ∀ᵐ cf ∂μc, ∫⁻ A, g A ∂hamLaw M cf ≤ B) : ∫⁻ w, g (H w) ∂P ≤ B := by
  rw [lintegral_comp_eq_mixture hH hg, hc]
  exact (lintegral_mono_ae h).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

end QD.Lib.AnnealedLaw
