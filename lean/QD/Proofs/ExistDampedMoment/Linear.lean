module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Basic

/-!
# The linear integral equation `z u = ∫_c^u (α z + β)` with a bounded measurable coefficient and an arbitrary forcing

Variation of constants where `β` is interval integrable; `z = 0` elsewhere. No assumption is made on `β`: where it is not
integrable, neither is `α z + β`, and the interval integral is `0`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace QD.ExistDampedMoment

variable {α : ℝ → ℝ} {β : ℝ → ℂ} {c t K : ℝ}

lemma intervalIntegrable_coeff (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) (a b : ℝ) :
    IntervalIntegrable α volume a b :=
  (intervalIntegrable_const (c := K)).mono_fun' hα.aestronglyMeasurable (ae_of_all _ hK)

/-- The exponential of the primitive of the coefficient. -/
noncomputable def expPrim (α : ℝ → ℝ) (c u : ℝ) : ℝ := Real.exp (∫ r in c..u, α r)

lemma continuous_expPrim (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) : Continuous (expPrim α c) :=
  Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (intervalIntegrable_coeff hα hK) c)

/-- The solution by variation of constants. -/
noncomputable def vcSol (α : ℝ → ℝ) (β : ℝ → ℂ) (c u : ℝ) : ℂ :=
  expPrim α c u • ∫ s in c..u, (expPrim α c s)⁻¹ • β s

lemma intervalIntegrable_weighted (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {a b : ℝ}
    (hβ : IntervalIntegrable β volume a b) : IntervalIntegrable (fun s => (expPrim α c s)⁻¹ • β s) volume a b :=
  hβ.continuousOn_smul ((continuous_expPrim hα hK).inv₀ fun _ => (Real.exp_pos _).ne').continuousOn

lemma continuousOn_vcSol (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) (hβ : IntervalIntegrable β volume c t) :
    ContinuousOn (vcSol α β c) (uIcc c t) :=
  (continuous_expPrim hα hK).continuousOn.smul
    (intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_weighted hα hK hβ) left_mem_uIcc)

lemma absolutelyContinuous_expPrim (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (expPrim α c) a b := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hA : LipschitzWith K.toNNReal fun u => ∫ r in c..u, α r := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (intervalIntegrable_coeff hα hK c x)
      (intervalIntegrable_coeff hα hK c y), Real.coe_toNNReal K hK0, Real.dist_eq]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hK r
  have hI : IsCompact ((fun u => ∫ r in c..u, α r) '' uIcc a b) := isCompact_uIcc.image hA.continuous
  have hconv : Convex ℝ ((fun u => ∫ r in c..u, α r) '' uIcc a b) :=
    ((isPreconnected_uIcc.image _ hA.continuous.continuousOn).ordConnected).convex
  obtain ⟨L, hL⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero hconv hI
  exact (hL.comp hA.lipschitzOnWith (mapsTo_image _ _)).absolutelyContinuousOnInterval

/-- The real equation: the variation of constants formula solves it. -/
lemma integral_vc_real (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {g : ℝ → ℝ} {u : ℝ}
    (hg : IntervalIntegrable g volume c u) :
    ∫ s in c..u, (α s * (expPrim α c s * ∫ r in c..s, (expPrim α c r)⁻¹ * g r) + g s)
      = expPrim α c u * ∫ r in c..u, (expPrim α c r)⁻¹ * g r := by
  have hw : IntervalIntegrable (fun r => (expPrim α c r)⁻¹ * g r) volume c u :=
    hg.continuousOn_mul ((continuous_expPrim hα hK).inv₀ fun _ => (Real.exp_pos _).ne').continuousOn
  have key := (absolutelyContinuous_expPrim (c := c) hα hK c u).integral_deriv_mul_eq_sub
    (hw.absolutelyContinuousOnInterval_intervalIntegral (c := c) left_mem_uIcc)
  rw [intervalIntegral.integral_same, mul_zero, sub_zero] at key
  rw [← key]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hw.ae_hasDerivAt_integral, (intervalIntegrable_coeff hα hK c u).ae_hasDerivAt_integral]
    with s hs hs' hmem
  have hmem' := uIoc_subset_uIcc hmem
  have h1 : HasDerivAt (expPrim α c) (expPrim α c s * α s) s := (hs' hmem' c left_mem_uIcc).exp
  rw [h1.deriv, (hs hmem' c left_mem_uIcc).deriv, mul_inv_cancel_left₀ (show expPrim α c s ≠ 0 from
    (Real.exp_pos _).ne')]
  ring

lemma intervalIntegrable_vc_rhs (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) (hβ : IntervalIntegrable β volume c t) :
    IntervalIntegrable (fun s => α s • vcSol α β c s + β s) volume c t := by
  refine IntervalIntegrable.add ?_ hβ
  have h := (continuousOn_vcSol hα hK hβ).intervalIntegrable (μ := volume)
  refine IntervalIntegrable.mono_fun' (h.norm.const_mul K) (hα.aestronglyMeasurable.smul h.def'.aestronglyMeasurable)
    (ae_of_all _ fun s => ?_)
  change ‖α s • vcSol α β c s‖ ≤ K * ‖vcSol α β c s‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)

lemma integral_vcSol (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {u : ℝ} (hβ : IntervalIntegrable β volume c u) :
    ∫ s in c..u, (α s • vcSol α β c s + β s) = vcSol α β c u := by
  have hL : ∀ L : ℂ →L[ℝ] ℝ, L (∫ s in c..u, (α s • vcSol α β c s + β s)) = L (vcSol α β c u) := by
    intro L
    have hg : IntervalIntegrable (fun s => L (β s)) volume c u := ⟨L.integrable_comp hβ.1, L.integrable_comp hβ.2⟩
    have hsol : ∀ s ∈ uIcc c u,
        L (vcSol α β c s) = expPrim α c s * ∫ r in c..s, (expPrim α c r)⁻¹ * L (β r) := by
      intro s hs
      have hw := intervalIntegrable_weighted (c := c) hα hK (hβ.mono_set (uIcc_subset_uIcc_left hs))
      rw [vcSol, map_smul, smul_eq_mul, ← L.intervalIntegral_comp_comm hw]
      simp only [map_smul, smul_eq_mul]
    rw [← L.intervalIntegral_comp_comm (intervalIntegrable_vc_rhs hα hK hβ), hsol u right_mem_uIcc,
      ← integral_vc_real hα hK hg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [map_add, map_smul, smul_eq_mul, hsol s hs]
  exact Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)

/-- A continuous solution of `e u = ∫_c^u α e` vanishes. -/
lemma eq_zero_of_integral_eq (hK : ∀ r, ‖α r‖ ≤ K) {e : ℝ → ℂ} {u : ℝ} (hcu : c ≤ u)
    (he : ContinuousOn e (Icc c u)) (heq : ∀ r ∈ Icc c u, e r = ∫ s in c..r, α s • e s) :
    ∀ r ∈ Icc c u, e r = 0 := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set f : ℝ → ℝ := IccExtend hcu fun x => ‖e x‖ with hf
  have hfc : Continuous f := (continuousOn_iff_continuous_domRestrict.1 he).norm.Icc_extend'
  have hfe : ∀ r ∈ Icc c u, f r = ‖e r‖ := fun r hr => by rw [hf, IccExtend_of_mem _ _ hr]
  have hf0 : ∀ r, 0 ≤ f r := fun r => norm_nonneg _
  set g : ℝ → ℝ := fun r => ∫ s in c..r, f s with hg
  have hgd : ∀ r, HasDerivAt g (f r) r := fun r => hfc.integral_hasStrictDerivAt c r |>.hasDerivAt
  have hg0 : ∀ r ∈ Icc c u, 0 ≤ g r := fun r hr => intervalIntegral.integral_nonneg hr.1 fun s _ => hf0 s
  have hle : ∀ r ∈ Icc c u, ‖e r‖ ≤ K * g r := by
    intro r hr
    rw [heq r hr, hg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (ae_of_all _ fun s hs => ?_)
      (Continuous.intervalIntegrable (continuous_const.mul hfc) _ _)
    rw [norm_smul, hfe s ⟨hs.1.le, hs.2.trans hr.2⟩]
    exact mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)
  have hgz : ∀ r ∈ Icc c u, g r = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := f) (K := K)
      (fun r _ => (hgd r).continuousAt.continuousWithinAt) (fun r _ => (hgd r).hasDerivWithinAt)
      intervalIntegral.integral_same fun r hr => ?_
    have hr' := Ico_subset_Icc_self hr
    rw [Real.norm_of_nonneg (hf0 r), Real.norm_of_nonneg (hg0 r hr'), hfe r hr']
    exact hle r hr'
  intro r hr
  have h := hle r hr
  rw [hgz r hr, mul_zero] at h
  exact norm_le_zero_iff.1 h

/-- The set of the times up to which `f` is integrable is measurable. -/
lemma measurableSet_integrableUpTo (f : ℝ → ℂ) (c : ℝ) : MeasurableSet {r : ℝ | IntegrableOn f (Ioc c r)} := by
  have h : IsLowerSet {r : ℝ | IntegrableOn f (Ioc c r)} := fun a b hab ha =>
    IntegrableOn.mono_set ha (Ioc_subset_Ioc_right hab)
  exact h.ordConnected.measurableSet

/-- A function which is `vcSol` up to the integrability time of `f` and `0` after it: its product with `α` is integrable. -/
lemma intervalIntegrable_indicator_sol (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {u : ℝ} (hcu : c ≤ u)
    (hβ : IntervalIntegrable β volume c u) (G : Set ℝ) (hG : MeasurableSet G) {w : ℝ → ℂ}
    (hw : ∀ r ∈ Ioc c u, w r = G.indicator (vcSol α β c) r) :
    IntervalIntegrable (fun s => α s • w s + β s) volume c u := by
  have h := (intervalIntegrable_vc_rhs hα hK hβ).sub hβ
  simp only [add_sub_cancel_right] at h
  refine IntervalIntegrable.add ?_ hβ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcu] at h ⊢
  refine IntegrableOn.congr_fun (h.indicator hG) (fun s hs => ?_) measurableSet_Ioc
  rw [hw s hs]
  by_cases hsG : s ∈ G <;> simp [hsG]

/-- The solution of the equation: variation of constants where the forcing is integrable, `0` elsewhere. -/
noncomputable def linSol (α : ℝ → ℝ) (β : ℝ → ℂ) (c u : ℝ) : ℂ :=
  open Classical in if IntervalIntegrable β volume c u then vcSol α β c u else 0

lemma linSol_eq_integral (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {u : ℝ} (hcu : c ≤ u) :
    linSol α β c u = ∫ s in c..u, (α s • linSol α β c s + β s) := by
  have hgood : ∀ r, c ≤ r → IntervalIntegrable β volume c r →
      linSol α β c r = ∫ s in c..r, (α s • linSol α β c s + β s) := by
    intro r hcr hr
    have heq : ∀ s ∈ uIcc c r, linSol α β c s = vcSol α β c s := fun s hs => by
      rw [linSol, ite_eq_left (hr.mono_set (uIcc_subset_uIcc_left hs))]
    rw [heq r right_mem_uIcc, ← integral_vcSol hα hK hr]
    exact intervalIntegral.integral_congr fun s hs => by simp only [heq s hs]
  by_cases hu : IntervalIntegrable β volume c u
  · exact hgood u hcu hu
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℂ, f = fun s => α s • linSol α β c s + β s := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Set ℝ, G = {r : ℝ | IntegrableOn β (Ioc c r)} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := hG ▸ measurableSet_integrableUpTo β c
  have hmem : ∀ r, c ≤ r → (r ∈ G ↔ IntervalIntegrable β volume c r) := fun r hr => by
    rw [hG, mem_ofPred_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  have h0 : linSol α β c u = 0 := by rw [linSol, ite_eq_right hu]
  rw [h0, ← hfdef]
  refine (intervalIntegral.integral_undef fun hf => hu ?_).symm
  have hF : ContinuousOn (fun r => ∫ s in c..r, f s) (uIcc c u) :=
    intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hz : ∀ r ∈ Ioc c u, linSol α β c r = G.indicator (fun r => ∫ s in c..r, f s) r := by
    intro r hr
    by_cases h : IntervalIntegrable β volume c r
    · rw [indicator_of_mem ((hmem r hr.1.le).2 h), hfdef]
      exact hgood r hr.1.le h
    · rw [indicator_of_notMem (fun h' => h ((hmem r hr.1.le).1 h')), linSol, ite_eq_right h]
  have hαz : IntervalIntegrable (fun s => α s • linSol α β c s) volume c u := by
    have h := hF.intervalIntegrable (μ := volume)
    have h' : IntervalIntegrable (fun s => α s • ∫ r in c..s, f r) volume c u := by
      refine IntervalIntegrable.mono_fun' (h.norm.const_mul K) (hα.aestronglyMeasurable.smul h.def'.aestronglyMeasurable)
        (ae_of_all _ fun s => ?_)
      change ‖α s • ∫ r in c..s, f r‖ ≤ K * ‖∫ r in c..s, f r‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hK s) (norm_nonneg _)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcu] at h' ⊢
    refine IntegrableOn.congr_fun (h'.indicator hGm) (fun s hs => ?_) measurableSet_Ioc
    rw [hz s hs]
    by_cases hsG : s ∈ G
    · simp only [indicator_of_mem hsG]
    · simp only [indicator_of_notMem hsG, smul_zero]
  have h := hf.sub hαz
  simpa only [hfdef, add_sub_cancel_left] using h

/-- Every solution of the equation is `vcSol`, where the forcing is integrable. -/
lemma eq_vcSol_of_integral_eq (hα : Measurable α) (hK : ∀ r, ‖α r‖ ≤ K) {w : ℝ → ℂ} (hct : c ≤ t)
    (hβ : IntervalIntegrable β volume c t) (hw : ∀ r, c ≤ r → w r = ∫ s in c..r, (α s • w s + β s)) :
    w t = vcSol α β c t := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℂ, f = fun s => α s • w s + β s := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Set ℝ, G = {r : ℝ | IntegrableOn f (Ioc c r)} := ⟨_, rfl⟩
  have hGm : MeasurableSet G := hG ▸ measurableSet_integrableUpTo f c
  have hmem : ∀ r, c ≤ r → (r ∈ G ↔ IntervalIntegrable f volume c r) := fun r hr => by
    rw [hG, mem_ofPred_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  have hwf : ∀ r, c ≤ r → w r = ∫ s in c..r, f s := fun r hr => by rw [hfdef]; exact hw r hr
  have hsub : ∀ r ∈ Icc c t, IntervalIntegrable β volume c r := fun r hr =>
    hβ.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hr))
  have hgood : ∀ u ∈ Icc c t, IntervalIntegrable f volume c u → w u = vcSol α β c u := by
    intro u hu hf
    have hwc : ContinuousOn w (Icc c u) := by
      refine ContinuousOn.congr ?_ fun r hr => hwf r hr.1
      exact (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc).mono Icc_subset_uIcc
    have hvc : ContinuousOn (vcSol α β c) (Icc c u) := (continuousOn_vcSol hα hK (hsub u hu)).mono Icc_subset_uIcc
    have h := eq_zero_of_integral_eq (α := α) (e := fun r => w r - vcSol α β c r) hK hu.1 (hwc.sub hvc) (fun r hr => by
      have hrt : r ∈ Icc c t := ⟨hr.1, hr.2.trans hu.2⟩
      have hfr : IntervalIntegrable f volume c r :=
        hf.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hr))
      rw [hwf r hr.1, ← integral_vcSol hα hK (hsub r hrt),
        ← intervalIntegral.integral_sub hfr (intervalIntegrable_vc_rhs hα hK (hsub r hrt))]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hfdef, smul_sub]
      abel) u (right_mem_Icc.2 hu.1)
    exact sub_eq_zero.1 h
  have hall : IntervalIntegrable (fun s => α s • w s + β s) volume c t := by
    refine intervalIntegrable_indicator_sol hα hK hct hβ G hGm fun r hr => ?_
    have hrt : r ∈ Icc c t := ⟨hr.1.le, hr.2⟩
    by_cases h : IntervalIntegrable f volume c r
    · rw [indicator_of_mem ((hmem r hr.1.le).2 h)]
      exact hgood r hrt h
    · rw [indicator_of_notMem (fun h' => h ((hmem r hr.1.le).1 h')), hwf r hr.1.le]
      exact intervalIntegral.integral_undef h
  exact hgood t (right_mem_Icc.2 hct) (hfdef ▸ hall)

end QD.ExistDampedMoment
