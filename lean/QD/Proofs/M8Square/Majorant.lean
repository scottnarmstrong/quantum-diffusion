module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lemma 13.10, item (9): the measurable majorant of the statement

The statement asks for a measurable `f_m ≥ f` (everywhere, in `ℝ≥0∞`) with `∫⁻ f_m ≤ C R⁸ n_obs⁵`. The chain bound gives
`f ≤ h` off a null set `N` with `h` integrable, `h ≥ 0` almost everywhere and `E h ≤ K`; the values of the stretches are only
almost everywhere measurable (they are written along the free path), so `exists_majorant` takes a measurable version `g` of
`h` and puts `f_m = ∞` on a measurable null set containing `N` and `{h ≠ g}`, `f_m = ofReal g` elsewhere.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **A measurable majorant from an almost-everywhere bound by an integrable function.** -/
theorem exists_majorant {f h : Ω → ℝ} {N : Set Ω} (hN : P N = 0) (hfh : ∀ ω, ω ∉ N → f ω ≤ h ω)
    (hint : Integrable h P) (h0 : 0 ≤ᵐ[P] h) {K : ℝ} (hK : ∫ ω, h ω ∂P ≤ K) :
    ∃ fm : Ω → ℝ≥0∞, Measurable fm ∧ (∀ ω, ENNReal.ofReal (f ω) ≤ fm ω) ∧ ∫⁻ ω, fm ω ∂P ≤ ENNReal.ofReal K := by
  classical
  have hae := hint.aemeasurable
  set g := hae.mk h with hg
  have hgm : Measurable g := hae.measurable_mk
  have hhg : h =ᵐ[P] g := hae.ae_eq_mk
  set N' := toMeasurable P (N ∪ {ω | h ω ≠ g ω}) with hN'
  have hN'0 : P N' = 0 := by
    rw [hN', measure_toMeasurable]
    refine measure_union_null hN ?_
    exact hhg
  have hsub : N ∪ {ω | h ω ≠ g ω} ⊆ N' := subset_toMeasurable _ _
  refine ⟨fun ω => if ω ∈ N' then ∞ else ENNReal.ofReal (g ω), ?_, fun ω => ?_, ?_⟩
  · exact Measurable.ite (measurableSet_toMeasurable _ _) measurable_const hgm.ennreal_ofReal
  · by_cases hω : ω ∈ N'
    · simp only [hω, ↓reduceIte, le_top]
    · simp only [hω, ↓reduceIte]
      have h1 : ω ∉ N := fun h => hω (hsub (Or.inl h))
      have h2 : h ω = g ω := by
        by_contra hne
        exact hω (hsub (Or.inr hne))
      exact ENNReal.ofReal_le_ofReal ((hfh ω h1).trans h2.le)
  · have hcongr : (fun ω => if ω ∈ N' then ∞ else ENNReal.ofReal (g ω)) =ᵐ[P] fun ω => ENNReal.ofReal (h ω) := by
      have hae' : ∀ᵐ ω ∂P, ω ∉ N' := measure_eq_zero_iff_ae_notMem.1 hN'0
      filter_upwards [hae'] with ω hω
      have h2 : h ω = g ω := by
        by_contra hne
        exact hω (hsub (Or.inr hne))
      simp only [hω, ↓reduceIte, h2]
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint h0]
    exact ENNReal.ofReal_le_ofReal hK

end QD.M8Square
