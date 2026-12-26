module

public import UnboundedSpectral.Proofs.StoneFormula.Cutoff
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# A difference of two finite measures with a continuous density on a closed interval

If `∫ g dμ₁ - ∫ g dμ₂ = ∫_{[a,b]} g w` for every continuous `g` vanishing off `[a, b]` (`w` continuous), and `μ₁`, `μ₂` have
the same atoms at `a` and `b`, then the same identity holds for every bounded Borel `F : ℝ → ℂ` vanishing off `[a, b]`.

Proof: the cutoffs of `Cutoff.lean` give the identity on `(a, b)` for bounded continuous test functions; then the finite
measures `μ₁|_(a,b) + w⁻ dx|_(a,b)` and `μ₂|_(a,b) + w⁺ dx|_(a,b)` have the same integrals of bounded continuous functions, so
they are equal (Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`); the endpoints add the atoms.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace UnboundedSpectral.StoneFormula

variable {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {a b : ℝ} {w : ℝ → ℝ}

/-- The identity on `(a, b)` for bounded continuous test functions. -/
theorem setIntegral_Ioo_sub_eq (hw : Continuous w)
    (htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc a b → g x = 0) →
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x in Icc a b, g x * w x)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x in Ioo a b, f x ∂μ₁ - ∫ x in Ioo a b, f x ∂μ₂ = ∫ x in Ioo a b, f x * w x := by
  have hb : ∀ x, ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc a b))
  have h1 := tendsto_integral_cutoff_smul (μ := μ₁) a b f.continuous.aestronglyMeasurable (Eventually.of_forall hb)
  have h2 := tendsto_integral_cutoff_smul (μ := μ₂) a b f.continuous.aestronglyMeasurable (Eventually.of_forall hb)
  have h3 := tendsto_integral_cutoff_smul (μ := volume.restrict (Icc a b)) a b
    (f := fun x => f x * w x) (f.continuous.mul hw).aestronglyMeasurable (C := ‖f‖ * M)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => by
      rw [norm_mul]; exact mul_le_mul (hb x) (hM x hx) (norm_nonneg _) (norm_nonneg _)))
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Icc_self] at h3
  refine tendsto_nhds_unique (h1.sub h2) (h3.congr fun n => ?_)
  have := htest (fun x => cutoff a b n x * f x) ((continuous_cutoff a b n).mul f.continuous)
    (fun x hx => by rw [cutoff_eq_zero n (fun h => hx (Ioo_subset_Icc_self h)), zero_mul])
  simp only [smul_eq_mul]
  rw [this]
  exact integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)

/-- `v • F` is integrable on `(a, b)` for continuous `v` and bounded measurable `F`. -/
theorem integrableOn_Ioo_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → ℝ} (hv : Continuous v)
    {F : ℝ → E} (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    IntegrableOn (fun x => v x • F x) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn (s := Icc a b))
  refine Integrable.of_bound (hv.aestronglyMeasurable.smul hF.aestronglyMeasurable) (M * C)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx => ?_))
  rw [norm_smul]
  exact mul_le_mul (hM x (Ioo_subset_Icc_self hx)) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hM x (Ioo_subset_Icc_self hx)))

/-- The finite measure `μ|_(a,b) + w⁺ dx|_(a,b)`. -/
noncomputable def shiftedMeasure (μ : Measure ℝ) (a b : ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  μ.restrict (Ioo a b) + (volume.restrict (Ioo a b)).withDensity fun x => ENNReal.ofReal (w x)

theorem isFiniteMeasure_withDensity_Ioo (hw : Continuous w) :
    IsFiniteMeasure ((volume.restrict (Ioo a b)).withDensity fun x => ENNReal.ofReal (w x)) :=
  isFiniteMeasure_withDensity_ofReal (hw.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).hasFiniteIntegral

theorem isFiniteMeasure_shiftedMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (hw : Continuous w) :
    IsFiniteMeasure (shiftedMeasure μ a b w) := by
  have := isFiniteMeasure_withDensity_Ioo (a := a) (b := b) hw
  unfold shiftedMeasure
  infer_instance

theorem integral_shiftedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hw : Continuous w) {g : ℝ → E} (hg : StronglyMeasurable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x ∂(shiftedMeasure μ a b w) = ∫ x in Ioo a b, g x ∂μ + ∫ x in Ioo a b, max (w x) 0 • g x := by
  have := isFiniteMeasure_withDensity_Ioo (a := a) (b := b) hw
  rw [shiftedMeasure, integral_add_measure
    (Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC))
    (Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)),
    integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (w x)) hw.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

/-- The two shifted measures are equal. -/
theorem shiftedMeasure_eq (hw : Continuous w)
    (htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc a b → g x = 0) →
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x in Icc a b, g x * w x) :
    shiftedMeasure μ₁ a b (fun x => -w x) = shiftedMeasure μ₂ a b w := by
  have := isFiniteMeasure_shiftedMeasure (a := a) (b := b) (w := fun x => -w x) μ₁ hw.neg
  have := isFiniteMeasure_shiftedMeasure (a := a) (b := b) μ₂ hw
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hb : ∀ x, ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm
  rw [integral_shiftedMeasure (w := fun x => -w x) μ₁ hw.neg f.continuous.stronglyMeasurable hb,
    integral_shiftedMeasure μ₂ hw f.continuous.stronglyMeasurable hb]
  have hA := setIntegral_Ioo_sub_eq hw htest f
  have hp := integrableOn_Ioo_smul (a := a) (b := b) (v := fun x => max (w x) 0) (hw.max continuous_const) f.continuous.stronglyMeasurable hb
  have hn := integrableOn_Ioo_smul (a := a) (b := b) (v := fun x => max (-w x) 0) (hw.neg.max continuous_const) f.continuous.stronglyMeasurable hb
  simp only [smul_eq_mul] at hp hn ⊢
  have hd : ∫ x in Ioo a b, f x * w x =
      (∫ x in Ioo a b, max (w x) 0 * f x) - ∫ x in Ioo a b, max (-w x) 0 * f x := by
    rw [← integral_sub hp hn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_mul, max_zero_sub_eq_self, mul_comm]
  linarith

/-- The identity on `(a, b)` for bounded measurable complex `F`. -/
theorem setIntegral_Ioo_sub_eq_complex (hw : Continuous w)
    (htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc a b → g x = 0) →
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x in Icc a b, g x * w x)
    {F : ℝ → ℂ} (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ∫ x in Ioo a b, F x ∂μ₁ - ∫ x in Ioo a b, F x ∂μ₂ = ∫ x in Ioo a b, (w x : ℂ) * F x := by
  have h := congrArg (fun ν => ∫ x, F x ∂ν) (shiftedMeasure_eq hw htest)
  rw [integral_shiftedMeasure (w := fun x => -w x) μ₁ hw.neg hF hC, integral_shiftedMeasure μ₂ hw hF hC] at h
  have hp := integrableOn_Ioo_smul (a := a) (b := b) (v := fun x => max (w x) 0) (hw.max continuous_const) hF hC
  have hn := integrableOn_Ioo_smul (a := a) (b := b) (v := fun x => max (-w x) 0) (hw.neg.max continuous_const) hF hC
  simp only [Complex.real_smul] at h hp hn
  have hd : ∫ x in Ioo a b, (w x : ℂ) * F x =
      (∫ x in Ioo a b, (max (w x) 0 : ℝ) * F x) - ∫ x in Ioo a b, (max (-w x) 0 : ℝ) * F x := by
    rw [← integral_sub hp hn]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_eq_self]
  rw [hd]
  linear_combination h

/-- An integrable `F` vanishing off `[a, b]`, `a < b`: its integral is the integral over `(a, b)` plus the atoms. -/
theorem integral_eq_Ioo_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℝ} (hab : a < b) {F : ℝ → E} (hF : Integrable F μ) (hF0 : ∀ x, x ∉ Icc a b → F x = 0) :
    ∫ x, F x ∂μ = ∫ x in Ioo a b, F x ∂μ + μ.real {a} • F a + μ.real {b} • F b := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF0, ← Ico_union_right hab.le, ← Ioo_union_left hab,
    setIntegral_union ?_ (measurableSet_singleton b) hF.integrableOn hF.integrableOn,
    setIntegral_union ?_ (measurableSet_singleton a) hF.integrableOn hF.integrableOn,
    integral_singleton, integral_singleton]
  all_goals exact disjoint_singleton_right.2 fun h => by simp_all

/-- **The extension**: from continuous test functions and equal endpoint atoms to bounded Borel `F` vanishing off
`[a, b]`. -/
theorem integral_sub_eq_of_test (hw : Continuous w)
    (htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc a b → g x = 0) →
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x in Icc a b, g x * w x)
    (ha : μ₁.real {a} = μ₂.real {a}) (hb : μ₁.real {b} = μ₂.real {b})
    {F : ℝ → ℂ} (hFm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hF0 : ∀ x, x ∉ Icc a b → F x = 0) :
    ∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂ = ∫ x in Icc a b, F x * (w x : ℂ) := by
  have hi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable F μ := fun μ _ =>
    Integrable.of_bound hFm.aestronglyMeasurable C (Eventually.of_forall hC)
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [integral_eq_Ioo_add hab (hi μ₁) hF0, integral_eq_Ioo_add hab (hi μ₂) hF0, ha, hb,
      integral_Icc_eq_integral_Ioo]
    have h := setIntegral_Ioo_sub_eq_complex hw htest hFm.stronglyMeasurable hC
    rw [← funext fun x => mul_comm (w x : ℂ) (F x)]
    linear_combination h
  · have hF : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], ∫ x, F x ∂μ = μ.real {a} • F a := fun μ _ => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {a}) (fun x hx => hF0 x (by simpa using hx)),
        integral_singleton]
    rw [hF μ₁, hF μ₂, ha, sub_self, Icc_self, Measure.restrict_eq_zero.2 Real.volume_singleton, integral_zero_measure]
  · have hF : F = 0 := funext fun x => hF0 x fun h => (h.1.trans h.2).not_gt hab
    simp [hF]

end UnboundedSpectral.StoneFormula
