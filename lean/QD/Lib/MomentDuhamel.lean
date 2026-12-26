module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Set.OrdConnected
public import QD.Defs.M3.Band
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import QD.Defs.M3.Increments
public import QD.Lib.Direction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QD.Lib.MomentForcing
public import QD.Lib.MomentKernel

/-!
# Library: the damped Duhamel formula for the moment of order two hundred
-/

/-!
## Calculus on an interval: integration by parts with a primitive, Duhamel's formula, and solutions of the damped equation

* `smul_integral_eq`: `f(b) ∫ₐᵇ g = ∫ₐᵇ f'(u) ∫ₐᵘ g + ∫ₐᵇ f g` for `f ∈ C¹` and integrable `g`.
* `duhamel_id`: a continuous solution of `D(u) = D(s₀) + ∫_{s₀}^u (-b D + F)` satisfies `e^{B(s₁)} D(s₁) = D(s₀) + ∫ e^{B} F`,
  `B(u) = ∫_{s₀}^u b`.
* `exp_primitive_integral`: `∫_{s₀}^{s₁} e^{B} b = e^{B(s₁)} - 1`.
* `damped_solution`: a function `y` with `y(u) = M(u) + ∫_{s₀}^u (-b y + R)` (Lean's integral, `0` when not integrable) has an
  integrable integrand, when a continuous `Z` solves the same equation with an extra continuous forcing `F` (then `Z - y` is the
  Duhamel solution, which bounds `y`).
-/

public section

open MeasureTheory Set Filter Topology

namespace QD.Lib.Moment

section Parts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Integration by parts against a primitive**: `f(b) ∫ₐᵇ g = ∫ₐᵇ f'(u) ∫ₐᵘ g du + ∫ₐᵇ f g`. -/
lemma smul_integral_eq {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {g : ℝ → V} (hg : IntervalIntegrable g volume a b) :
    f b • ∫ u in a..b, g u = (∫ u in a..b, deriv f u • ∫ r in a..u, g r) + ∫ u in a..b, f u • g u := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hfc : Continuous (deriv f) := ContDiff.continuous_deriv hf le_rfl
  have hfd : Differentiable ℝ f := ContDiff.differentiable hf (by norm_num)
  have h1 : IntervalIntegrable (fun u => deriv f u • ∫ r in a..u, g r) volume a b :=
    ((hfc.continuousOn).smul (intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc)).intervalIntegrable
  have h2 : IntervalIntegrable (fun u => f u • g u) volume a b := hg.continuousOn_smul hfd.continuous.continuousOn
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_
  let L : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  change L _ = 0
  have hd : IntervalIntegrable (fun u => L (g u)) volume a b := ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
  have e1 : L (∫ u in a..b, g u) = ∫ u in a..b, L (g u) := (L.intervalIntegral_comp_comm hg).symm
  have e2 : L (∫ u in a..b, f u • g u) = ∫ u in a..b, f u * L (g u) := by
    rw [← L.intervalIntegral_comp_comm h2]
    simp only [map_smul, smul_eq_mul]
  have e3 : L (∫ u in a..b, deriv f u • ∫ r in a..u, g r) = ∫ u in a..b, deriv f u * ∫ r in a..u, L (g r) := by
    rw [← L.intervalIntegral_comp_comm h1]
    refine intervalIntegral.integral_congr fun u hu => ?_
    simp only [map_smul, smul_eq_mul]
    rw [L.intervalIntegral_comp_comm (hg.mono_set (uIcc_subset_uIcc_left hu))]
  have hfa : AbsolutelyContinuousOnInterval f a b := hf.contDiffOn.absolutelyContinuousOnInterval
  have hG := hd.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have key := hfa.integral_deriv_mul_eq_sub hG
  have hae : ∫ u in a..b, (deriv f u * (∫ r in a..u, L (g r)) + f u * deriv (fun u => ∫ r in a..u, L (g r)) u)
      = ∫ u in a..b, (deriv f u * (∫ r in a..u, L (g r)) + f u * L (g u)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd.ae_hasDerivAt_integral] with u hu hmem
    rw [(hu (uIoc_subset_uIcc hmem) a left_mem_uIcc).deriv]
  have h3 : IntervalIntegrable (fun u => deriv f u * ∫ r in a..u, L (g r)) volume a b :=
    ((hfc.continuousOn).mul (intervalIntegral.continuousOn_primitive_interval' hd left_mem_uIcc)).intervalIntegrable
  have h4 : IntervalIntegrable (fun u => f u * L (g u)) volume a b := hd.continuousOn_mul hfd.continuous.continuousOn
  rw [hae, intervalIntegral.integral_add h3 h4, intervalIntegral.integral_same, mul_zero, sub_zero] at key
  rw [map_sub, map_add, map_smul, e1, e2, e3, smul_eq_mul, key, sub_self]

end Parts

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The derivative of `u ↦ c + ∫_{s₀}^u φ` at an interior point, for `φ` continuous on `[s₀, s₁]`. -/
lemma hasDerivAt_primitive {s₀ s₁ u : ℝ} {φ : ℝ → E} (hφ : ContinuousOn φ (Icc s₀ s₁)) (hu : u ∈ Ioo s₀ s₁) :
    HasDerivAt (fun w => ∫ v in s₀..w, φ v) (φ u) u := by
  have hsub : Icc s₀ u ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hu.2.le
  have hint : IntervalIntegrable φ volume s₀ u :=
    (hφ.mono hsub).intervalIntegrable_of_Icc hu.1.le
  have hmeas : StronglyMeasurableAtFilter φ (𝓝 u) volume :=
    (hφ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hφ.continuousAt (Icc_mem_nhds hu.1 hu.2))

/-- **Duhamel's formula**: `e^{B(s₁)} D(s₁) = D(s₀) + ∫_{s₀}^{s₁} e^{B} F` for a continuous solution of
`D(u) = D(s₀) + ∫_{s₀}^u (-b D + F)`, `B(u) = ∫_{s₀}^u b`. -/
lemma duhamel_id {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} {D F : ℝ → E} (hb : ContinuousOn b (Icc s₀ s₁))
    (hF : ContinuousOn F (Icc s₀ s₁)) (hD : ContinuousOn D (Icc s₀ s₁))
    (heq : ∀ u ∈ Icc s₀ s₁, D u = D s₀ + ∫ v in s₀..u, (-b v) • D v + F v) :
    Real.exp (∫ v in s₀..s₁, b v) • D s₁ = D s₀ + ∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) • F v := by
  set B : ℝ → ℝ := fun u => ∫ v in s₀..u, b v with hB
  have hBc : ContinuousOn B (Icc s₀ s₁) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s₁) (f := b)
      ((hb.integrableOn_compact isCompact_Icc).mono_set (by rw [uIcc_of_le hs]))
    rwa [uIcc_of_le hs] at this
  have hφ : ContinuousOn (fun v => (-b v) • D v + F v) (Icc s₀ s₁) := (hb.neg.smul hD).add hF
  have hG : ContinuousOn (fun v => Real.exp (B v) • F v) (Icc s₀ s₁) := (Real.continuous_exp.comp_continuousOn hBc).smul hF
  have hderiv : ∀ u ∈ Ioo s₀ s₁, HasDerivAt (fun u => Real.exp (B u) • D u) (Real.exp (B u) • F u) u := by
    intro u hu
    have hB' : HasDerivAt B (b u) u := hasDerivAt_primitive hb hu
    have hD' : HasDerivAt D ((-b u) • D u + F u) u := by
      have h := (hasDerivAt_primitive hφ hu).const_add (D s₀)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with w hw
      exact heq w hw
    have := (HasDerivAt.exp hB').smul hD'
    convert this using 1
    rw [smul_add, smul_smul, add_comm _ ((Real.exp (B u) * b u) • D u), ← add_assoc, ← add_smul]
    simp
  have hcont : ContinuousOn (fun u => Real.exp (B u) • D u) (Icc s₀ s₁) :=
    (Real.continuous_exp.comp_continuousOn hBc).smul hD
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont hderiv (hG.intervalIntegrable_of_Icc hs)
  have hB0 : B s₀ = 0 := intervalIntegral.integral_same
  simp only [hB0, Real.exp_zero, one_smul] at hftc
  change Real.exp (B s₁) • D s₁ = D s₀ + ∫ v in s₀..s₁, Real.exp (B v) • F v
  rw [hftc]
  abel

/-- `∫_{s₀}^{s₁} e^{B} b = e^{B(s₁)} - 1`, `B(u) = ∫_{s₀}^u b`. -/
lemma exp_primitive_integral {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁)) :
    ∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) * b v = Real.exp (∫ r in s₀..s₁, b r) - 1 := by
  set B : ℝ → ℝ := fun u => ∫ v in s₀..u, b v with hB
  have hBc : ContinuousOn B (Icc s₀ s₁) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s₁) (f := b)
      ((hb.integrableOn_compact isCompact_Icc).mono_set (by rw [uIcc_of_le hs]))
    rwa [uIcc_of_le hs] at this
  have hderiv : ∀ u ∈ Ioo s₀ s₁, HasDerivAt (fun u => Real.exp (B u)) (Real.exp (B u) * b u) u :=
    fun u hu => HasDerivAt.exp (hasDerivAt_primitive hb hu)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (Real.continuous_exp.comp_continuousOn hBc) hderiv
    (((Real.continuous_exp.comp_continuousOn hBc).mul hb).intervalIntegrable_of_Icc hs)
  have hB0 : B s₀ = 0 := intervalIntegral.integral_same
  rw [hftc]
  simp only [Function.comp_apply, hB0, Real.exp_zero]
  rfl

end Duhamel

section Damped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Solutions of the damped equation.** Let `y(u) = M(u) + ∫_{s₀}^u (-b y + R)` on `[s₀, s₁]` (Lean's integral, `0` when the
integrand is not integrable), with `M` continuous and `M(s₀) = 0`, and let a continuous `Z` satisfy
`Z(u) = Z(s₀) + M(u) + ∫_{s₀}^u (-b Z + R + F)` with `F` continuous and `R` integrable. Then the integrand of `y` is integrable
on `[s₀, s₁]`, and `e^{B(u)} (Z(u) - y(u)) = Z(s₀) + ∫_{s₀}^u e^{B} F` for `u ∈ [s₀, s₁]`. -/
lemma damped_solution {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} {M y Z R F : ℝ → E}
    (hb : ContinuousOn b (Icc s₀ s₁)) (hM : ContinuousOn M (Icc s₀ s₁)) (hM0 : M s₀ = 0)
    (hZ : ContinuousOn Z (Icc s₀ s₁)) (hR : IntervalIntegrable R volume s₀ s₁) (hF : ContinuousOn F (Icc s₀ s₁))
    (hy : ∀ u ∈ Icc s₀ s₁, y u = M u + ∫ v in s₀..u, (-b v) • y v + R v)
    (hZe : ∀ u ∈ Icc s₀ s₁, Z u = Z s₀ + M u + ∫ v in s₀..u, (-b v) • Z v + R v + F v) :
    IntervalIntegrable (fun v => (-b v) • y v + R v) volume s₀ s₁ ∧
      ∀ u ∈ Icc s₀ s₁, Real.exp (∫ v in s₀..u, b v) • (Z u - y u) =
        Z s₀ + ∫ v in s₀..u, Real.exp (∫ r in s₀..v, b r) • F v := by
  classical
  set g : ℝ → E := fun v => (-b v) • y v + R v with hg
  set A : Set ℝ := {u | u ∈ Icc s₀ s₁ ∧ IntervalIntegrable g volume s₀ u} with hA
  have hRu : ∀ u ∈ Icc s₀ s₁, IntervalIntegrable R volume s₀ u := fun u hu =>
    hR.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs]; exact ⟨hu.1, hu.2⟩))
  have hcont_int : ∀ {φ : ℝ → E}, ContinuousOn φ (Icc s₀ s₁) → ∀ u ∈ Icc s₀ s₁, IntervalIntegrable φ volume s₀ u :=
    fun hφ u hu => (hφ.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  set B : ℝ → ℝ := fun u => ∫ v in s₀..u, b v with hB
  -- the Duhamel formula on every `[s₀, u]` with `u ∈ A`
  have hduh : ∀ u ∈ A, Real.exp (B u) • (Z u - y u) = Z s₀ + ∫ v in s₀..u, Real.exp (B v) • F v := by
    rintro u ⟨hu, hgu⟩
    have hsub : Icc s₀ u ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hu.2
    have hgw : ∀ w ∈ Icc s₀ u, IntervalIntegrable g volume s₀ w := fun w hw =>
      hgu.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hu.1]; exact ⟨hw.1, hw.2⟩))
    have hyc : ContinuousOn y (Icc s₀ u) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' hgu left_mem_uIcc
      rw [uIcc_of_le hu.1] at hp
      exact ((hM.mono hsub).add hp).congr fun w hw => hy w (hsub hw)
    have hZR : ∀ w ∈ Icc s₀ u, IntervalIntegrable (fun v => (-b v) • Z v + R v + F v) volume s₀ w := fun w hw =>
      ((hcont_int (hb.neg.smul hZ) w (hsub hw)).add (hRu w (hsub hw))).add (hcont_int hF w (hsub hw))
    have hy0 : y s₀ = 0 := by
      rw [hy s₀ ⟨le_rfl, hs⟩, hM0, intervalIntegral.integral_same, add_zero]
    have heq : ∀ w ∈ Icc s₀ u, (Z - y) w = (Z - y) s₀ + ∫ v in s₀..w, (-b v) • (Z - y) v + F v := by
      intro w hw
      simp only [Pi.sub_apply, hy0, sub_zero]
      rw [hZe w (hsub hw), hy w (hsub hw)]
      have : (fun v => (-b v) • (Z v - y v) + F v) = fun v => ((-b v) • Z v + R v + F v) - g v := by
        funext v
        simp only [hg, smul_sub]
        abel
      rw [this, intervalIntegral.integral_sub (hZR w hw) (hgw w hw)]
      abel
    have := duhamel_id hu.1 (hb.mono hsub) (hF.mono hsub) ((hZ.mono hsub).sub hyc) heq
    simpa [hy0] using this
  -- `y` agrees with a piecewise continuous function, hence is bounded and measurable
  set Dx : ℝ → E := fun u => Real.exp (-B u) • (Z s₀ + ∫ v in s₀..u, Real.exp (B v) • F v) with hDx
  have hBc : ContinuousOn B (Icc s₀ s₁) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s₁) (f := b)
      ((hb.integrableOn_compact isCompact_Icc).mono_set (by rw [uIcc_of_le hs]))
    rwa [uIcc_of_le hs] at this
  have hDxc : ContinuousOn Dx (Icc s₀ s₁) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := s₀) (b₂ := s₁)
      (((Real.continuous_exp.comp_continuousOn hBc).smul hF).intervalIntegrable_of_Icc hs) left_mem_uIcc
    rw [uIcc_of_le hs] at hp
    exact (Real.continuous_exp.comp_continuousOn hBc.neg).smul (continuousOn_const.add hp)
  have hyA : ∀ u ∈ A, y u = Z u - Dx u := by
    intro u hu
    have h := hduh u hu
    have h' : Z u - y u = Dx u := by
      rw [hDx]
      simp only
      rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [← h']
    abel
  have hynA : ∀ u ∈ Icc s₀ s₁, u ∉ A → y u = M u := by
    intro u hu hnA
    have : ¬IntervalIntegrable g volume s₀ u := fun h => hnA ⟨hu, h⟩
    rw [hy u hu, intervalIntegral.integral_undef this, add_zero]
  have hAoc : A.OrdConnected := by
    refine ⟨fun x hx z hz w hw => ⟨⟨hx.1.1.trans hw.1, hw.2.trans hz.1.2⟩, ?_⟩⟩
    exact hz.2.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hz.1.1)]; exact ⟨hx.1.1.trans hw.1, hw.2⟩))
  have hAm : MeasurableSet A := hAoc.measurableSet
  have hpw : EqOn y (A.piecewise (fun u => Z u - Dx u) M) (Icc s₀ s₁) := by
    intro u hu
    by_cases hua : u ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hua, hyA u hua]
    · rw [piecewise_eq_of_notMem _ _ _ hua, hynA u hu hua]
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hZ.sub hDxc)
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  obtain ⟨C3, hC3⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hybd : ∀ u ∈ Icc s₀ s₁, ‖y u‖ ≤ max C1 C2 := by
    intro u hu
    by_cases hua : u ∈ A
    · rw [hyA u hua]; exact (hC1 u hu).trans (le_max_left _ _)
    · rw [hynA u hu hua]; exact (hC2 u hu).trans (le_max_right _ _)
  have hymeas : AEStronglyMeasurable y (volume.restrict (Icc s₀ s₁)) := by
    have h1 : AEStronglyMeasurable (fun u => Z u - Dx u) (volume.restrict (Icc s₀ s₁)) :=
      (hZ.sub hDxc).aestronglyMeasurable measurableSet_Icc
    have h2 : AEStronglyMeasurable M (volume.restrict (Icc s₀ s₁)) := hM.aestronglyMeasurable measurableSet_Icc
    have h3 := AEStronglyMeasurable.piecewise hAm (h1.mono_measure Measure.restrict_le_self)
      (h2.mono_measure Measure.restrict_le_self)
    exact h3.congr ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => (hpw hu).symm))
  have hbint : IntervalIntegrable (fun v => (-b v) • y v) volume s₀ s₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
    refine Integrable.of_bound (C := C3 * max C1 C2) ?_ ?_
    · exact (hb.neg.aestronglyMeasurable measurableSet_Icc).smul hymeas
    · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_)
      rw [norm_smul, norm_neg]
      exact mul_le_mul (hC3 u hu) (hybd u hu) (norm_nonneg _) ((norm_nonneg _).trans (hC3 u hu))
  have hgint : IntervalIntegrable g volume s₀ s₁ := hbint.add hR
  have hall : ∀ u ∈ Icc s₀ s₁, u ∈ A := fun u hu =>
    ⟨hu, hgint.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs]; exact ⟨hu.1, hu.2⟩))⟩
  exact ⟨hgint, fun u hu => hduh u (hall u hu)⟩

end Damped

end QD.Lib.Moment

end

/-!
## The pathwise equation of one entry of `h^{-202} Y^{[200eᵢ]}` minus the damped moment

On one path and one entry: the displaced entry of `X⁺` is `x₀ + a(u) + ∫ (Q + R)` (martingale part `a`, drift `XSX + X_res`
split as `Q + R`), that of `K⁺` is a `C¹` function `k` with derivative `k'` (the entry of `KSK`), the damping factor is
`f = h^{-202}` with `f' = -b f`, `b = 101 h²`, and Itô's product rule gives `f a = C + ∫ f' a`. A solution `y` of the damped
equation `y = C + ∫ (-b y + f R)` then satisfies Duhamel's formula
`e^{B(u)} (Z(u) - y(u)) = Z(s₀) + ∫_{s₀}^u e^{B} f (Q - k')`, with `Z = f (x₀ + a + ∫(Q + R) - k)` (proof of Lemma 7.12).
-/

public section

open MeasureTheory Set

namespace QD.Lib.Moment

/-- **The pathwise Duhamel formula for one entry.** -/
lemma entry_duhamel {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {f b : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ContinuousOn b (Icc s₀ s₁))
    (hfb : ∀ v ∈ Icc s₀ s₁, deriv f v = -b v * f v) {a k k' Q R Cm y : ℝ → ℂ} {x₀ : ℂ}
    (ha : ContinuousOn a (Icc s₀ s₁)) (ha0 : a s₀ = 0) (hk : ∀ v ∈ Icc s₀ s₁, HasDerivAt k (k' v) v)
    (hk' : ContinuousOn k' (Icc s₀ s₁)) (hQ : ContinuousOn Q (Icc s₀ s₁)) (hR : IntervalIntegrable R volume s₀ s₁)
    (hC : ContinuousOn Cm (Icc s₀ s₁)) (hC0 : Cm s₀ = 0)
    (hprod : ∀ u ∈ Icc s₀ s₁, f u • a u = Cm u + ∫ v in s₀..u, deriv f v • a v)
    (hy : ∀ u ∈ Icc s₀ s₁, y u = Cm u + ∫ v in s₀..u, (-b v) • y v + f v • R v) :
    let Z : ℝ → ℂ := fun v => f v • (x₀ + a v + (∫ w in s₀..v, Q w + R w) - k v)
    IntervalIntegrable (fun v => (-b v) • y v + f v • R v) volume s₀ s₁ ∧
      ∀ u ∈ Icc s₀ s₁, Real.exp (∫ v in s₀..u, b v) • (Z u - y u) =
        Z s₀ + ∫ v in s₀..u, Real.exp (∫ r in s₀..v, b r) • (f v • (Q v - k' v)) := by
  intro Z
  have hfc : Continuous f := hf.continuous
  have hfd : Differentiable ℝ f := ContDiff.differentiable hf (by norm_num)
  have hdfc : Continuous (deriv f) := ContDiff.continuous_deriv hf le_rfl
  have hsub : ∀ u ∈ Icc s₀ s₁, Icc s₀ u ⊆ Icc s₀ s₁ := fun u hu => Icc_subset_Icc le_rfl hu.2
  have hcint : ∀ {φ : ℝ → ℂ}, ContinuousOn φ (Icc s₀ s₁) → ∀ u ∈ Icc s₀ s₁, IntervalIntegrable φ volume s₀ u :=
    fun hφ u hu => (hφ.mono (hsub u hu)).intervalIntegrable_of_Icc hu.1
  have hRu : ∀ u ∈ Icc s₀ s₁, IntervalIntegrable R volume s₀ u := fun u hu =>
    hR.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs]; exact ⟨hu.1, hu.2⟩))
  have hQR : IntervalIntegrable (fun w => Q w + R w) volume s₀ s₁ := (hQ.intervalIntegrable_of_Icc hs).add hR
  have hP : ContinuousOn (fun v => ∫ w in s₀..v, Q w + R w) (Icc s₀ s₁) := by
    have := intervalIntegral.continuousOn_primitive_interval' hQR left_mem_uIcc
    rwa [uIcc_of_le hs] at this
  have hkc : ContinuousOn k (Icc s₀ s₁) := fun v hv => (hk v hv).continuousAt.continuousWithinAt
  have hZc : ContinuousOn Z (Icc s₀ s₁) :=
    hfc.continuousOn.smul (((continuousOn_const.add ha).add hP).sub hkc)
  have hfR : IntervalIntegrable (fun v => f v • R v) volume s₀ s₁ := hR.continuousOn_smul hfc.continuousOn
  have hF : ContinuousOn (fun v => f v • (Q v - k' v)) (Icc s₀ s₁) := hfc.continuousOn.smul (hQ.sub hk')
  refine damped_solution hs hb hC hC0 hZc hfR hF hy fun u hu => ?_
  -- the four pieces of `Z(u) - Z(s₀)`
  have hu' := hsub u hu
  have h1 : f u • x₀ = f s₀ • x₀ + ∫ v in s₀..u, deriv f v • x₀ := by
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hfd x) (hdfc.intervalIntegrable _ _), sub_smul]
    abel
  have h2 : f u • (∫ w in s₀..u, Q w + R w) =
      (∫ v in s₀..u, deriv f v • ∫ w in s₀..v, Q w + R w) + ∫ v in s₀..u, f v • (Q v + R v) :=
    smul_integral_eq hf (hQR.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hs]; exact ⟨hu.1, hu.2⟩)))
  have h3 : f u • k u = f s₀ • k s₀ + ∫ v in s₀..u, deriv f v • k v + f v • k' v := by
    have hd : ∀ x ∈ uIcc s₀ u, HasDerivAt (fun v => f v • k v) (deriv f x • k x + f x • k' x) x := by
      intro x hx
      rw [uIcc_of_le hu.1] at hx
      have := (hfd x).hasDerivAt.smul (hk x (hsub u hu hx))
      rwa [add_comm] at this
    have hint : IntervalIntegrable (fun v => deriv f v • k v + f v • k' v) volume s₀ u :=
      hcint ((hdfc.continuousOn.smul hkc).add (hfc.continuousOn.smul hk')) u hu
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    abel
  have h4 := hprod u hu
  -- integrability of the pieces on `[s₀, u]`
  have i1 : IntervalIntegrable (fun v => deriv f v • x₀) volume s₀ u := hcint (hdfc.continuousOn.smul continuousOn_const) u hu
  have i2 : IntervalIntegrable (fun v => deriv f v • a v) volume s₀ u := hcint (hdfc.continuousOn.smul ha) u hu
  have i3 : IntervalIntegrable (fun v => deriv f v • ∫ w in s₀..v, Q w + R w) volume s₀ u :=
    hcint (hdfc.continuousOn.smul hP) u hu
  have i4 : IntervalIntegrable (fun v => f v • (Q v + R v)) volume s₀ u :=
    (hcint hQ u hu |>.add (hRu u hu)).continuousOn_smul hfc.continuousOn
  have i5 : IntervalIntegrable (fun v => deriv f v • k v + f v • k' v) volume s₀ u :=
    hcint ((hdfc.continuousOn.smul hkc).add (hfc.continuousOn.smul hk')) u hu
  have hZ0 : Z s₀ = f s₀ • (x₀ - k s₀) := by
    simp only [Z, ha0, intervalIntegral.integral_same, add_zero]
  have hcongr : ∫ v in s₀..u, (-b v) • Z v + f v • R v + f v • (Q v - k' v) =
      ∫ v in s₀..u, (deriv f v • x₀ + deriv f v • a v + deriv f v • (∫ w in s₀..v, Q w + R w) +
        f v • (Q v + R v) - (deriv f v • k v + f v • k' v)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    have hv' := hsub u hu hv
    simp only [Z, hfb v hv', smul_smul, smul_add, smul_sub]
    abel
  rw [hcongr, intervalIntegral.integral_sub (((i1.add i2).add i3).add i4) i5, intervalIntegral.integral_add
    ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, hZ0]
  simp only [Z]
  rw [smul_sub, smul_add, smul_add, h1, h2, h3, h4, smul_sub]
  abel

end QD.Lib.Moment

end

/-!
## Scalar facts of the stopped interval

* Live times have `1 - t + η > 0`: `h ≤ 2h₀` on the whole interval `[s_in, σ]` and `h → ∞` at `t = 1 + η` (with `h = 0` past it,
  Lean's `x^{-1/2} = 0` for `x ≤ 0`).
* The damping factor `f(t) = (1 + η - t)^{101} = h^{-202}` with `f' = -101 h² f`; `h ≥ h₀` after `s_in`.
* `𝗆ᵢ = h^{-202} ‖Y^{[200eᵢ]}‖` (`QD.displacementError`).
* `𝗍(t) = 2 log(h(t)/h₀)` and `e^{-101·2 log 2} = 2^{-202}`.
* The derivative `∂ₜ K_t = K_t S K_t` of the walk kernel, entrywise.
* Entries of an integral of a continuous matrix function.
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Lib.Moment

/-- `x^{-1/2} = 0` for `x ≤ 0` (Lean's real power). -/
lemma rpow_neg_half_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ^ (-(1 / 2 : ℝ)) = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · rw [Real.rpow_def_of_neg hx]
    have : Real.cos (-(1 / 2 : ℝ) * Real.pi) = 0 := by
      rw [neg_mul, Real.cos_neg, one_div, inv_mul_eq_div, Real.cos_pi_div_two]
    rw [this, mul_zero]
  · exact Real.zero_rpow (by norm_num)

/-- **Live times are before `1 + η`.** If `h₀ ≥ 1` and `h ≤ 2h₀` on all of `[s_in, T]`, then `1 - t + η > 0` there. -/
lemma pos_of_height_le {η : ℝ} {sIn T : ℝ≥0} (h1 : 1 ≤ heightLength (1 - sIn) η)
    (H : ∀ t : ℝ≥0, sIn ≤ t → t ≤ T → heightLength (1 - t) η ≤ 2 * heightLength (1 - sIn) η) :
    ∀ t : ℝ≥0, sIn ≤ t → t ≤ T → 0 < 1 - (t : ℝ) + η := by
  set h₀ := heightLength (1 - sIn) η with hh₀
  have hx₀ : 0 < 1 - (sIn : ℝ) + η := by
    by_contra hneg
    push Not at hneg
    have : h₀ = 0 := by rw [hh₀, heightLength, rpow_neg_half_of_nonpos hneg]
    linarith
  have hsq₀ : h₀ ^ 2 = (1 - (sIn : ℝ) + η)⁻¹ := heightLength_sq hx₀
  have hh0 : 0 < h₀ := by linarith
  intro t ht htT
  by_contra hneg
  push Not at hneg
  -- the time `t' = 1 + η - 1/(8 h₀²)` lies in `(s_in, t]` and has `h(t') = √8 h₀ > 2 h₀`
  set δ := 1 / (8 * h₀ ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδx : δ < 1 - (sIn : ℝ) + η := by
    have : 1 - (sIn : ℝ) + η = 1 / h₀ ^ 2 := by rw [hsq₀, one_div, inv_inv]
    rw [this, hδ, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith
  set t' : ℝ≥0 := (1 + η - δ).toNNReal with ht'
  have ht'v : ((t' : ℝ)) = 1 + η - δ := Real.coe_toNNReal _ (by linarith [sIn.coe_nonneg])
  have h1' : sIn ≤ t' := by rw [← NNReal.coe_le_coe, ht'v]; linarith
  have h2' : t' ≤ T := by
    rw [← NNReal.coe_le_coe, ht'v]
    have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 htT
    linarith
  have hpos' : 0 < 1 - (t' : ℝ) + η := by rw [ht'v]; linarith
  have hsq' : heightLength (1 - t') η ^ 2 = 8 * h₀ ^ 2 := by
    rw [heightLength_sq hpos', ht'v, show 1 - (1 + η - δ) + η = δ by ring, hδ, one_div, inv_inv]
  have hle := H t' h1' h2'
  have hpos'' : 0 < heightLength (1 - t') η := heightLength_pos hpos'
  nlinarith

/-- The damping factor `f(t) = (1 + η - t)^{101}`. -/
noncomputable def damp (η : ℝ) (t : ℝ) : ℝ := (1 + η - t) ^ 101

lemma damp_contDiff (η : ℝ) : ContDiff ℝ 2 (damp η) := by
  unfold damp
  fun_prop

lemma damp_eq {η t : ℝ} (h : 0 < 1 - t + η) : damp η t = (heightLength (1 - t) η ^ 202)⁻¹ := by
  rw [show (202 : ℕ) = 2 * 101 by norm_num, pow_mul, heightLength_sq h, inv_pow, inv_inv, damp,
    show (1 : ℝ) + η - t = 1 - t + η by ring]

lemma deriv_damp {η t : ℝ} (h : 0 < 1 - t + η) :
    deriv (damp η) t = -(101 * heightLength (1 - t) η ^ 2) * damp η t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + η - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 + η)
  have hd : HasDerivAt (damp η) (((101 : ℕ) : ℝ) * (1 + η - t) ^ (101 - 1) * (-1)) t :=
    (hasDerivAt_pow 101 (1 + η - t)).comp t h1
  rw [hd.deriv, heightLength_sq h, damp, show (1 : ℝ) + η - t = 1 - t + η by ring]
  set x := 1 - t + η with hx
  have hx0 : x ≠ 0 := h.ne'
  rw [show (101 : ℕ) - 1 = 100 by norm_num, pow_succ]
  field_simp
  push_cast
  ring

/-- `h(t) ≥ h(s)` for `s ≤ t` (with `1 - t + η > 0`). -/
lemma heightLength_mono {η s t : ℝ} (hst : s ≤ t) (ht : 0 < 1 - t + η) :
    heightLength (1 - s) η ≤ heightLength (1 - t) η := by
  have hs : 0 < 1 - s + η := by linarith
  have h1 := heightLength_pos hs
  have h2 := heightLength_pos ht
  have : heightLength (1 - s) η ^ 2 ≤ heightLength (1 - t) η ^ 2 := by
    rw [heightLength_sq hs, heightLength_sq ht]
    exact inv_anti₀ ht (by linarith)
  nlinarith

variable {Λ : Finset (Fin 3 → ℤ)}

/-- `𝗆ᵢ = h^{-202} ‖Y^{[200eᵢ]}‖`. -/
lemma displacementError_eq {τ η : ℝ} (h : 0 < τ + η) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError τ η i X K = (heightLength τ η ^ 202)⁻¹ * ‖dsp i 200 (X - K)‖ := by
  have hh := heightLength_pos h
  set hl := heightLength τ η
  have e : (Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (hl : ℂ)) ^ Numbers.displacementPower * (X - K) x y)) =
      (((hl ^ 200)⁻¹ : ℝ) : ℂ) • dsp i 200 (X - K) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dsp, siteDisplace,
      QD.Lib.displacementMonomial_single, Numbers.displacementPower, Pi.sub_apply]
    push_cast
    rw [div_pow]
    field_simp
  rw [displacementError, e, matOpNorm_eq_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.rpow_neg hh.le, Real.rpow_two, ← mul_assoc, ← mul_inv, ← pow_add]

/-- `𝗍(t) = ∫_{s}^{t} h² = 2 log(h(t)/h(s))`. -/
lemma dampingTime_eq {η s t : ℝ} (hst : s ≤ t) (ht : 0 < 1 - t + η) :
    M3.dampingTime (fun u => heightLength (1 - u) η) s t =
      2 * Real.log (heightLength (1 - t) η / heightLength (1 - s) η) := by
  have hs : 0 < 1 - s + η := by linarith
  have e1 : M3.dampingTime (fun u => heightLength (1 - u) η) s t = ∫ u in s..t, (1 + η - u)⁻¹ := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hst] at hu
    simp only
    rw [heightLength_sq (by linarith [hu.2])]
    ring_nf
  rw [e1, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) (1 + η),
    integral_inv_of_pos (by linarith) (by linarith)]
  have h1 := heightLength_pos ht
  have h2 := heightLength_pos hs
  rw [← Real.log_rpow (div_pos h1 h2), Real.rpow_two, div_pow, heightLength_sq ht, heightLength_sq hs]
  rw [inv_div_inv]
  congr 1
  ring

/-- At a full doubling, `e^{-101 𝗍} = 2^{-202}`. -/
lemma exp_doubling : Real.exp (-101 * (2 * Real.log 2)) = 2 ^ (-202 : ℤ) := by
  rw [show -101 * (2 * Real.log 2) = Real.log 2 * (-202 : ℤ) by push_cast; ring, ← Real.rpow_def_of_pos two_pos,
    Real.rpow_intCast]

/-- The entry `(p, q)` as a continuous real-linear map. -/
noncomputable def entryCLM (p q : Λ) : Matrix Λ Λ ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A p q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma entryCLM_apply (p q : Λ) (A : Matrix Λ Λ ℂ) : entryCLM p q A = A p q := by
  simp [entryCLM]
  rfl

/-- Entries of the integral of a continuous matrix function. -/
lemma integral_apply {a b : ℝ} {φ : ℝ → Matrix Λ Λ ℂ} (hφ : ContinuousOn φ (uIcc a b)) (p q : Λ) :
    (∫ v in a..b, φ v) p q = ∫ v in a..b, φ v p q := by
  have : CompleteSpace (Matrix Λ Λ ℂ) := FiniteDimensional.complete ℝ _
  have := (entryCLM p q).intervalIntegral_comp_comm (hφ.intervalIntegrable (μ := volume))
  simp only [entryCLM_apply] at this
  exact this.symm

/-- **The walk kernel is differentiable**: `∂ₜ K_t = K_t S K_t`, entrywise, where `λ - tS` is invertible. -/
lemma hasDerivAt_walkKernel_entry {S : Matrix Λ Λ ℝ} {m : ℂ} {t : ℝ}
    (hu : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S)) (p q : Λ) :
    HasDerivAt (fun v : ℝ => walkKernel S v m (conj m) p q)
      ((walkKernel S t m (conj m) * cplx S * walkKernel S t m (conj m)) p q) t := by
  set g : ℝ → Matrix Λ Λ ℂ := fun v => walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - v • cplx S with hg
  have hgv : ∀ v : ℝ, g v = walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (v : ℂ) • cplx S := by
    intro v
    simp only [hg, Complex.coe_smul]
  have hgd : HasDerivAt g (-cplx S) t := by
    have := (hasDerivAt_id t).smul_const (cplx S)
    simpa [hg] using this.const_sub (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ))
  obtain ⟨U, hU⟩ := hu
  have hUt : (U : Matrix Λ Λ ℂ) = g t := by rw [hU, hgv]
  have hR : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix Λ Λ ℂ) ↑U⁻¹ ↑U⁻¹)) (g t) := by
    rw [← hUt]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) U
  have hinv := hR.comp_hasDerivAt t hgd
  have hK : (fun v : ℝ => walkKernel S v m (conj m)) = Ring.inverse ∘ g := by
    funext v
    simp only [Function.comp_apply, walkKernel, hgv, Matrix.nonsing_inv_eq_ringInverse]
  have hKt : walkKernel S t m (conj m) = ((U⁻¹ : (Matrix Λ Λ ℂ)ˣ) : Matrix Λ Λ ℂ) := by
    rw [walkKernel, ← hgv, ← hUt, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have h2 := (entryCLM p q).hasFDerivAt.comp_hasDerivAt t (hK ▸ hinv)
  convert h2 using 1
  · funext v
    simp
  · rw [hKt]
    simp [ContinuousLinearMap.mulLeftRight_apply]

end QD.Lib.Moment

end

/-!
## Entries: the displacement as a linear map, entries of integrals, and `∑_b X S_b X = X S X`
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The displacement `Z ↦ Z^{[200eᵢ]}` as a real-linear map. -/
def dspL (i : Fin 3) : Matrix Λ Λ ℂ →ₗ[ℝ] Matrix Λ Λ ℂ where
  toFun Z := dsp i 200 Z
  map_add' Z Z' := dsp_add i 200 Z Z'
  map_smul' r Z := by
    ext x y
    simp only [dsp, siteDisplace, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul]
    ring

/-- The weight of the entry `(p, q)` in the displacement. -/
def dw (i : Fin 3) (p q : Λ) : ℂ := ((displacementMonomial (Pi.single i 200) (p.1 - q.1) : ℤ) : ℂ)

lemma dsp_apply (i : Fin 3) (Z : Matrix Λ Λ ℂ) (p q : Λ) : dsp i 200 Z p q = dw i p q * Z p q := rfl

/-- Entries of an interval-integrable function with values in `Λ → Λ → ℂ` are interval integrable. -/
lemma pi_entry_intervalIntegrable {a b : ℝ} {φ : ℝ → (Λ → Λ → ℂ)} (hφ : IntervalIntegrable φ volume a b) (p q : Λ) :
    IntervalIntegrable (fun u => φ u p q) volume a b := by
  let L : (Λ → Λ → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℂ) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) p)
  exact ⟨L.integrable_comp hφ.1, L.integrable_comp hφ.2⟩

/-- Entries of the integral of an interval-integrable function with values in `Λ → Λ → ℂ`. -/
lemma pi_integral_apply {a b : ℝ} {φ : ℝ → (Λ → Λ → ℂ)} (hφ : IntervalIntegrable φ volume a b) (p q : Λ) :
    (∫ u in a..b, φ u) p q = ∫ u in a..b, φ u p q := by
  let L : (Λ → Λ → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℂ) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) p)
  exact (L.intervalIntegral_comp_comm hφ).symm

lemma matTimeIntegral_apply (Z : ℝ≥0 → Matrix Λ Λ ℂ) (a b : ℝ≥0) (p q : Λ) :
    M3.matTimeIntegral Z a b p q = ∫ u in (a : ℝ)..(b : ℝ), Z u.toNNReal p q := rfl

/-- `∑_b X S_b X = X S X` for the walk matrix. -/
lemma sum_root_sandwich (c : Cond) (X : Matrix Λ Λ ℂ) :
    ∑ b : Root Λ, X * cplx (rootMatrix (walkMatrix c Λ) b) * X = X * cplx (walkMatrix c Λ) * X := by
  have hs := QD.Lib.Direction.sum_rootMatrix c (walkMatrix c Λ) (fun x y hxy => by simp [walkMatrix, hxy])
  have hc : ∑ b : Root Λ, cplx (rootMatrix (walkMatrix c Λ) b) = cplx (walkMatrix c Λ) := by
    ext x y
    simp only [cplx, Matrix.sum_apply, Matrix.map_apply]
    rw [← Complex.ofReal_sum, ← Matrix.sum_apply, hs]
  rw [← hc, Finset.mul_sum, Finset.sum_mul]

end QD.Lib.Moment

end

/-!
## The matrix Duhamel formula on one path, and its norm bound

All entries of `h^{-202} Y^{[200eᵢ]}` minus the damped moment at once (`QD.Lib.Moment.entry_duhamel` entry by entry), and the
bound `‖Δ‖ ≤ e^{-B} ‖Z₀‖ + κ (1 - e^{-B})` when the forcing is at most `κ b` (proof of Lemma 7.12).
-/

public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Entries of a product of entrywise continuous matrix functions are continuous. -/
lemma continuousOn_mul_entry {s : Set ℝ} {A B : ℝ → Matrix Λ Λ ℂ} (hA : ∀ p q, ContinuousOn (fun v => A v p q) s)
    (hB : ∀ p q, ContinuousOn (fun v => B v p q) s) (p q : Λ) : ContinuousOn (fun v => (A v * B v) p q) s := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun j _ => (hA p j).mul (hB j q)

lemma continuousOn_of_entry {s : Set ℝ} {A : ℝ → Matrix Λ Λ ℂ} (hA : ∀ p q, ContinuousOn (fun v => A v p q) s) :
    ContinuousOn A s :=
  continuousOn_pi.2 fun p => continuousOn_pi.2 fun q => hA p q

lemma entry_of_continuousOn {s : Set ℝ} {A : ℝ → Matrix Λ Λ ℂ} (hA : ContinuousOn A s) (p q : Λ) :
    ContinuousOn (fun v => A v p q) s :=
  (continuous_apply q).comp_continuousOn ((continuous_apply p).comp_continuousOn hA)

/-- **The pathwise Duhamel formula for the matrix.** -/
lemma matrix_duhamel {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {f b : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hb : ContinuousOn b (Icc s₀ s₁))
    (hfb : ∀ v ∈ Icc s₀ s₁, deriv f v = -b v * f v) (i : Fin 3) {Sc : Matrix Λ Λ ℂ}
    {x Mx D Rr Kf Cm y : ℝ → Matrix Λ Λ ℂ}
    (hx : ∀ u ∈ Icc s₀ s₁, ∀ p q, x u p q = x s₀ p q + Mx u p q + ∫ v in s₀..u, D v p q)
    (hMc : ContinuousOn Mx (Icc s₀ s₁)) (hM0 : Mx s₀ = 0)
    (hD : ∀ p q, IntervalIntegrable (fun v => D v p q) volume s₀ s₁)
    (hDeq : ∀ v ∈ Icc s₀ s₁, D v = x v * Sc * x v + Rr v)
    (hKd : ∀ v ∈ Icc s₀ s₁, ∀ p q, HasDerivAt (fun w => Kf w p q) ((Kf v * Sc * Kf v) p q) v)
    (hCc : ContinuousOn Cm (Icc s₀ s₁)) (hC0 : Cm s₀ = 0)
    (hprod : ∀ u ∈ Icc s₀ s₁, ∀ p q,
      f u • (dw i p q * Mx u p q) = Cm u p q + ∫ v in s₀..u, deriv f v • (dw i p q * Mx v p q))
    (hy : ∀ u ∈ Icc s₀ s₁, ∀ p q,
      y u p q = Cm u p q + ∫ v in s₀..u, (-b v) • y v p q + f v • (dw i p q * Rr v p q)) :
    ContinuousOn x (Icc s₀ s₁) ∧ ContinuousOn Kf (Icc s₀ s₁) ∧
    ∀ u ∈ Icc s₀ s₁, Real.exp (∫ v in s₀..u, b v) • (f u • dsp i 200 (x u - Kf u) - y u) =
      f s₀ • dsp i 200 (x s₀ - Kf s₀) +
        ∫ v in s₀..u, Real.exp (∫ r in s₀..v, b r) • (f v • dsp i 200 (x v * Sc * x v - Kf v * Sc * Kf v)) := by
  have hsub : ∀ u ∈ Icc s₀ s₁, Icc s₀ u ⊆ Icc s₀ s₁ := fun u hu => Icc_subset_Icc le_rfl hu.2
  have hMe := entry_of_continuousOn hMc
  -- entries of `x` are continuous
  have hxe : ∀ p q, ContinuousOn (fun v => x v p q) (Icc s₀ s₁) := by
    intro p q
    have hP : ContinuousOn (fun v => ∫ w in s₀..v, D w p q) (Icc s₀ s₁) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hD p q) left_mem_uIcc
      rwa [uIcc_of_le hs] at this
    exact ((continuousOn_const.add (hMe p q)).add hP).congr fun u hu => hx u hu p q
  have hKe : ∀ p q, ContinuousOn (fun v => Kf v p q) (Icc s₀ s₁) := fun p q v hv =>
    (hKd v hv p q).continuousAt.continuousWithinAt
  have hSe : ∀ p q, ContinuousOn (fun _ : ℝ => Sc p q) (Icc s₀ s₁) := fun _ _ => continuousOn_const
  have hxSx : ∀ p q, ContinuousOn (fun v => (x v * Sc * x v) p q) (Icc s₀ s₁) :=
    continuousOn_mul_entry (continuousOn_mul_entry hxe hSe) hxe
  have hKSK : ∀ p q, ContinuousOn (fun v => (Kf v * Sc * Kf v) p q) (Icc s₀ s₁) :=
    continuousOn_mul_entry (continuousOn_mul_entry hKe hSe) hKe
  refine ⟨continuousOn_of_entry hxe, continuousOn_of_entry hKe, fun u hu => ?_⟩
  have hfc : Continuous f := hf.continuous
  -- the integrand is continuous
  have hΦ : ContinuousOn (fun v => Real.exp (∫ r in s₀..v, b r) •
      (f v • dsp i 200 (x v * Sc * x v - Kf v * Sc * Kf v))) (uIcc s₀ u) := by
    rw [uIcc_of_le hu.1]
    refine ContinuousOn.mono ?_ (hsub u hu)
    have hB : ContinuousOn (fun v => ∫ r in s₀..v, b r) (Icc s₀ s₁) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hb.intervalIntegrable_of_Icc (μ := volume) hs) left_mem_uIcc
      rwa [uIcc_of_le hs] at this
    refine continuousOn_of_entry fun p q => ?_
    simp only [Matrix.smul_apply, dsp_apply, Matrix.sub_apply]
    exact (Real.continuous_exp.comp_continuousOn hB).smul
      (hfc.continuousOn.smul (continuousOn_const.mul ((hxSx p q).sub (hKSK p q))))
  ext p q
  have he := (entry_duhamel hs hf hb hfb (a := fun v => dw i p q * Mx v p q) (k := fun v => dw i p q * Kf v p q)
    (k' := fun v => dw i p q * (Kf v * Sc * Kf v) p q) (Q := fun v => dw i p q * (x v * Sc * x v) p q)
    (R := fun v => dw i p q * Rr v p q) (Cm := fun v => Cm v p q) (y := fun v => y v p q) (x₀ := dw i p q * x s₀ p q)
    (continuousOn_const.mul (hMe p q)) (by simp [hM0]) (fun v hv => (hKd v hv p q).const_mul _)
    (continuousOn_const.mul (hKSK p q)) (continuousOn_const.mul (hxSx p q)) ?_
    (entry_of_continuousOn hCc p q) (by simp [hC0]) (fun u hu => hprod u hu p q) (fun u hu => hy u hu p q)).2 u hu
  · -- rewrite both sides entrywise
    have hZ : ∀ w ∈ Icc s₀ s₁, dw i p q * x s₀ p q + dw i p q * Mx w p q +
        (∫ v in s₀..w, dw i p q * (x v * Sc * x v) p q + dw i p q * Rr v p q) - dw i p q * Kf w p q =
        dw i p q * (x w p q - Kf w p q) := by
      intro w hw
      have hI : (∫ v in s₀..w, dw i p q * (x v * Sc * x v) p q + dw i p q * Rr v p q) =
          dw i p q * ∫ v in s₀..w, D v p q := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le hw.1] at hv
        simp only [hDeq v (hsub w hw hv), Matrix.add_apply]
        ring
      rw [hI, hx w hw p q]
      ring
    beta_reduce at he
    rw [hZ u hu, hZ s₀ (left_mem_Icc.2 hs)] at he
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, dsp_apply, integral_apply hΦ]
    rw [he]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [mul_sub]
  · -- the residual entries are interval integrable
    have h1 : IntervalIntegrable (fun v => dw i p q * (D v p q - (x v * Sc * x v) p q)) volume s₀ s₁ :=
      ((hD p q).sub ((hxSx p q).intervalIntegrable_of_Icc hs)).const_mul _
    refine h1.congr ?_
    rw [uIoc_of_le hs]
    intro v hv
    simp only [hDeq v (Ioc_subset_Icc_self hv), Matrix.add_apply, add_sub_cancel_left]

/-- **The norm bound from Duhamel's formula**: if `e^{B} Δ = Z₀ + ∫ e^{B} Φ` and `‖Φ‖ ≤ κ b`, `B = ∫ b`, then
`‖Δ‖ ≤ e^{-B} ‖Z₀‖ + κ (1 - e^{-B})`. -/
lemma duhamel_norm_bound {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc s₀ s₁))
    {Z₀ Δ : Matrix Λ Λ ℂ} {Φ : ℝ → Matrix Λ Λ ℂ} {κ : ℝ}
    (hΦb : ∀ v ∈ Icc s₀ s₁, ‖Φ v‖ ≤ κ * b v)
    (heq : Real.exp (∫ v in s₀..s₁, b v) • Δ = Z₀ + ∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) • Φ v) :
    ‖Δ‖ ≤ Real.exp (-∫ v in s₀..s₁, b v) * ‖Z₀‖ + κ * (1 - Real.exp (-∫ v in s₀..s₁, b v)) := by
  set B := ∫ v in s₀..s₁, b v with hBdef
  have hBc : ContinuousOn (fun v => ∫ r in s₀..v, b r) (Icc s₀ s₁) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hb.intervalIntegrable_of_Icc (μ := volume) hs) left_mem_uIcc
    rwa [uIcc_of_le hs] at this
  have hg : IntervalIntegrable (fun v => κ * (Real.exp (∫ r in s₀..v, b r) * b v)) volume s₀ s₁ :=
    (((Real.continuous_exp.comp_continuousOn hBc).mul hb).intervalIntegrable_of_Icc hs).const_mul κ
  have hI : ‖∫ v in s₀..s₁, Real.exp (∫ r in s₀..v, b r) • Φ v‖ ≤ κ * (Real.exp B - 1) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hs (Filter.Eventually.of_forall fun v hv => ?_) hg).trans ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (∫ r in s₀..v, b r) * ‖Φ v‖ ≤ Real.exp (∫ r in s₀..v, b r) * (κ * b v) :=
            mul_le_mul_of_nonneg_left (hΦb v (Ioc_subset_Icc_self hv)) (Real.exp_pos _).le
        _ = κ * (Real.exp (∫ r in s₀..v, b r) * b v) := by ring
    · rw [intervalIntegral.integral_const_mul, exp_primitive_integral hs hb]
  have h1 : Real.exp B * ‖Δ‖ ≤ ‖Z₀‖ + κ * (Real.exp B - 1) := by
    have := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hE : Real.exp (-B) * Real.exp B = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-B)
  calc ‖Δ‖ = Real.exp (-B) * (Real.exp B * ‖Δ‖) := by rw [← mul_assoc, hE, one_mul]
    _ ≤ Real.exp (-B) * (‖Z₀‖ + κ * (Real.exp B - 1)) := mul_le_mul_of_nonneg_left h1 hpos.le
    _ = Real.exp (-B) * ‖Z₀‖ + κ * (1 - Real.exp (-B)) := by
      rw [mul_add, show Real.exp (-B) * (κ * (Real.exp B - 1)) = κ * (Real.exp (-B) * Real.exp B - Real.exp (-B)) by ring,
        hE]

end QD.Lib.Moment

end
