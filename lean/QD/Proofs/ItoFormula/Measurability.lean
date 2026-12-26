module

public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.Process.Stopping

/-!
# Measurability of time integrals and of the Itô integrand of `φ(X)`

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.stronglyMeasurable_timeIntegral`: the time integral up to `u` of a strongly progressive real process is
  `ℱ u`-measurable (Fubini on `ℝ × Ω`, after freezing the process after `u`).
* `QD.ItoFormula.isStronglyProgressive_fderiv_apply` and `QD.ItoFormula.isStronglyProgressive_indicator`: the integrand
  `1_{s₀ ≤ s ≤ τ} Dφ(X_s)(σ_s)` is strongly progressive (the indicator through the progressive process `min s τ`).
* `QD.ItoFormula.continuous_primitive`: primitives `u ↦ ∫ₐᵘ g` are continuous on `ℝ≥0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

lemma stronglyMeasurable_integral_restrict {m : MeasurableSpace Ω} {g : ℝ × Ω → ℝ} (hg : StronglyMeasurable g)
    (a b : ℝ) : StronglyMeasurable fun ω => ∫ s in Ioc a b, g (s, ω) :=
  hg.integral_prod_left'

lemma stronglyMeasurable_integral_frozen {m : MeasurableSpace Ω} {f : ℝ≥0 → Ω → ℝ} (u : ℝ≥0)
    (hf : StronglyMeasurable fun p : Iic u × Ω => f p.1 p.2) :
    StronglyMeasurable fun ω => ∫ s in (0 : ℝ)..u, f s.toNNReal ω := by
  have h0 : Measurable fun x : ℝ => ((⟨min x.toNNReal u, min_le_right _ _⟩ : Iic u)) :=
    (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hφ : Measurable fun p : ℝ × Ω => ((⟨min p.1.toNNReal u, min_le_right _ _⟩ : Iic u), p.2) :=
    (h0.comp measurable_fst).prodMk measurable_snd
  have hg : StronglyMeasurable fun p : ℝ × Ω => f (min p.1.toNNReal u) p.2 := hf.comp_measurable hφ
  convert stronglyMeasurable_integral_restrict hg 0 u using 1
  funext ω
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only
  rw [min_eq_left]
  exact Real.toNNReal_le_iff_le_coe.2 hs.2

theorem stronglyMeasurable_timeIntegral {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyProgressive ℱ f) (u : ℝ≥0) :
    (@StronglyMeasurable _ _ _ (ℱ u)) fun ω => QD.timeIntegral (fun s => f s ω) 0 u := by
  simpa only [QD.timeIntegral, NNReal.coe_zero] using
    @stronglyMeasurable_integral_frozen Ω (ℱ u) f u (hf u)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem isStronglyProgressive_fderiv_apply {ℱ : Filtration ℝ≥0 mΩ} (φ : E → F) {X σ : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive ℱ X) (hσ : IsStronglyProgressive ℱ σ) :
    IsStronglyProgressive ℱ fun s ω => fderiv ℝ φ (X s ω) (σ s ω) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  intro u
  let _ : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
  have h1 : Measurable fun p : Iic u × Ω => fderiv ℝ φ (X p.1 p.2) :=
    (measurable_fderiv ℝ φ).comp (hX u).measurable
  have h2 : Measurable fun p : Iic u × Ω => σ p.1 p.2 := (hσ u).measurable
  exact (ContinuousLinearMap.measurable_apply₂.comp (h1.prodMk h2)).stronglyMeasurable

lemma le_untopA_min_iff (s : ℝ≥0) (τ : WithTop ℝ≥0) : s ≤ (min (s : WithTop ℝ≥0) τ).untopA ↔ (s : WithTop ℝ≥0) ≤ τ := by
  rcases eq_or_ne τ ⊤ with rfl | hρ'
  · rw [min_eq_left le_top]
    exact ⟨fun _ => le_top, fun _ => le_rfl⟩
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hρ'
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    change s ≤ min s r ↔ s ≤ r
    exact ⟨fun h => h.trans (min_le_right _ _), fun h => le_min le_rfl h⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem isStronglyProgressive_indicator {ℱ : Filtration ℝ≥0 mΩ} {h : ℝ≥0 → Ω → F} (hh : IsStronglyProgressive ℱ h)
    (s₀ : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStronglyProgressive ℱ fun s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator (h s) ω := by
  intro u
  let _ : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
  let mf : Iic u × Ω → ℝ≥0 := fun p => (min ((p.1 : ℝ≥0) : WithTop ℝ≥0) (τ p.2)).untopA
  have hm : StronglyMeasurable mf := isStronglyProgressive_min_stopping_time hτ u
  have hfst : Measurable fun p : Iic u × Ω => (p.1 : ℝ≥0) := measurable_fst.subtype_val
  have hm' : Measurable mf := hm.measurable
  have hS : MeasurableSet {p : Iic u × Ω | s₀ ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ mf p} :=
    (measurableSet_le measurable_const hfst).inter (measurableSet_le (f := fun p : Iic u × Ω => (p.1 : ℝ≥0))
      (g := mf) hfst hm')
  convert (hh u).indicator hS using 1
  ext p
  simp only [Set.indicator, mem_ofPred_eq, mf, le_untopA_min_iff]
  split_ifs <;> rfl

/-- Primitives are continuous on `ℝ≥0`. -/
theorem continuous_primitive {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ → G} {a : ℝ≥0}
    (h : ∀ T : ℝ≥0, IntervalIntegrable g volume a T) : Continuous fun u : ℝ≥0 => ∫ s in (a : ℝ)..u, g s := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  set T : ℝ≥0 := max a u + 1
  have hT : IntervalIntegrable g volume 0 T := ((h 0).symm.trans (h T))
  have ha : (a : ℝ) ∈ uIcc (0 : ℝ) T := by
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨a.2, by simp only [T, NNReal.coe_add, NNReal.coe_max, NNReal.coe_one]; linarith [le_max_left (a : ℝ) u]⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hT ha
  have hc' : ContinuousOn (fun v : ℝ≥0 => ∫ s in (a : ℝ)..v, g s) (Iic T) := by
    refine hc.comp NNReal.continuous_coe.continuousOn fun v hv => ?_
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨v.2, NNReal.coe_le_coe.2 hv⟩
  refine hc'.continuousAt (Iic_mem_nhds ?_)
  simp only [T]
  exact lt_of_le_of_lt (le_max_right a u) (lt_add_one _)

end QD.ItoFormula
