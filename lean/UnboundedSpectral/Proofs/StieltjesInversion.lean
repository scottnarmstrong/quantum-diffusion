module

public import UnboundedSpectral.Statements.StieltjesInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Proof of Stieltjes inversion with uniform boundary values

`π⁻¹ Im S(x + iη)` is the Poisson smoothing `∫ P_η(s - x) dμ(s)`. Fubini and the substitution `x = s + ηu` give
`∫ g(x) π⁻¹ Im S(x + iη) dx → ∫ g dμ` for continuous compactly supported `g`; uniform convergence gives the limit `∫ g f` when
`g` vanishes outside `[a, b]`. Testing on `g_n = min 1 (n · dist(·, Uᶜ))` identifies `μ` on the open subsets of `(a, b)`, and the
endpoints carry no atom because `μ{x} ≤ η Im S(x + iη)`.

The route (weak Stieltjes–Perron inversion through the Poisson kernel) follows an earlier formalization by S. Armstrong and A.
Loher.
-/

public section

open MeasureTheory Filter Topology Set

namespace UnboundedSpectral.StieltjesInversion

/-- The Poisson kernel of the upper half-plane. -/
private noncomputable def poisson (η u : ℝ) : ℝ := η / (Real.pi * (u ^ 2 + η ^ 2))

private theorem poisson_nonneg {η : ℝ} (hη : 0 ≤ η) (u : ℝ) : 0 ≤ poisson η u := by
  unfold poisson
  positivity

private theorem poisson_le {η : ℝ} (hη : 0 < η) (u : ℝ) : poisson η u ≤ 1 / (Real.pi * η) := by
  unfold poisson
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg u)]

private theorem continuous_poisson {η : ℝ} (hη : 0 < η) : Continuous (poisson η) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) fun u => by positivity

private theorem im_transform (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im / Real.pi = ∫ s, poisson η (s - x) ∂μ := by
  have hi : Integrable (fun s : ℝ => ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹) μ := by
    refine Integrable.of_bound (by fun_prop) η⁻¹ (Eventually.of_forall fun s => ?_)
    rw [norm_inv]
    refine inv_anti₀ hη ?_
    have := Complex.abs_im_le_norm ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))
    simpa [abs_of_pos hη] using this
  have him := integral_im hi
  simp only [RCLike.im_to_complex] at him
  rw [← him, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have h1 : ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I)).re = s - x := by simp
  have h2 : ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I)).im = -η := by simp
  change ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹.im / Real.pi = poisson η (s - x)
  rw [Complex.inv_im, Complex.normSq_apply, h1, h2, poisson, neg_neg, neg_mul_neg, ← sq, ← sq, div_div, mul_comm Real.pi]

private theorem integrable_prod (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) {η : ℝ} (hη : 0 < η) :
    Integrable (Function.uncurry fun x s : ℝ => g x * poisson η (s - x)) (volume.prod μ) := by
  have hb : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ * (1 / (Real.pi * η))) (volume.prod μ) :=
    (hg.integrable_of_hasCompactSupport hgc).norm.mul_prod (integrable_const _)
  have hc := continuous_poisson hη
  refine hb.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
    (Eventually.of_forall fun p => ?_)
  rw [Function.uncurry, norm_mul, Real.norm_of_nonneg (poisson_nonneg hη.le _)]
  exact mul_le_mul_of_nonneg_left (poisson_le hη _) (norm_nonneg _)

/-- The substitution `x = s + η u`. -/
private theorem integral_mul_poisson (g : ℝ → ℝ) (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ x, g x * poisson η (s - x) = ∫ u, g (s + η * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) := by
  have h1 := Measure.integral_comp_mul_left (fun y : ℝ => g (s + y) * poisson η (s - (s + y))) η
  rw [integral_add_left_eq_self (fun x : ℝ => g x * poisson η (s - x)) s, abs_of_pos (inv_pos.2 hη),
    smul_eq_mul] at h1
  have h2 : ∀ u, g (s + η * u) * poisson η (s - (s + η * u))
      = η⁻¹ * (g (s + η * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)) := by
    intro u
    have : (0 : ℝ) < 1 + u ^ 2 := by positivity
    unfold poisson
    rw [show (s - (s + η * u)) ^ 2 + η ^ 2 = η ^ 2 * (1 + u ^ 2) by ring]
    field_simp
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  exact (mul_left_cancel₀ (inv_ne_zero hη.ne') h1).symm

/-- Weak Stieltjes–Perron inversion. -/
private theorem tendsto_integral_mul (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun η : ℝ => ∫ x, g x * ∫ s, poisson η (s - x) ∂μ) (𝓝[>] 0) (𝓝 (∫ s, g s ∂μ)) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hk : Integrable fun u : ℝ => Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul _
  have hk1 : ∫ u : ℝ, Real.pi⁻¹ * (1 + u ^ 2)⁻¹ = 1 := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
  have hbound : ∀ s η u : ℝ,
      ‖g (s + η * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)‖ ≤ C * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹) := by
    intro s η u
    have h0 : (0 : ℝ) ≤ Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by positivity
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hC _) h0
  have hmeas : ∀ s η : ℝ,
      AEStronglyMeasurable (fun u : ℝ => g (s + η * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)) volume := fun s η =>
    (hg.comp (by fun_prop : Continuous fun u : ℝ => s + η * u)).aestronglyMeasurable.mul hk.aestronglyMeasurable
  have hpt : ∀ s : ℝ, Tendsto (fun η : ℝ => ∫ x, g x * poisson η (s - x)) (𝓝[>] 0) (𝓝 (g s)) := by
    intro s
    have h : Tendsto (fun η : ℝ => ∫ u, g (s + η * u) * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹)) (𝓝[>] 0)
        (𝓝 (∫ u, g s * (Real.pi⁻¹ * (1 + u ^ 2)⁻¹))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall (hmeas s))
        (Eventually.of_forall fun η => Eventually.of_forall (hbound s η)) (hk.const_mul C)
        (Eventually.of_forall fun u => Tendsto.mul_const _ ?_)
      have hc : Continuous fun η : ℝ => g (s + η * u) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [integral_const_mul, hk1, mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (integral_mul_poisson g s hη).symm
  have h : Tendsto (fun η : ℝ => ∫ s, (∫ x, g x * poisson η (s - x)) ∂μ) (𝓝[>] 0) (𝓝 (∫ s, g s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const C)
      (Eventually.of_forall hpt)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (integrable_prod μ hg hgc hη).integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine Eventually.of_forall fun s => ?_
      rw [integral_mul_poisson g s hη]
      refine (norm_integral_le_of_norm_le (hk.const_mul C) (Eventually.of_forall (hbound s η))).trans_eq ?_
      rw [integral_const_mul, hk1, mul_one]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [← integral_const_mul]
  exact (integral_integral_swap (integrable_prod μ hg hgc hη)).symm

/-- Stieltjes–Perron inversion with uniform boundary values on a compact interval. -/
theorem proof : UnboundedSpectral.StieltjesInversion.Stmt := by
  intro μ _ a b f hU
  have hU' : TendstoUniformlyOn (fun (η x : ℝ) => ∫ s, poisson η (s - x) ∂μ) f (𝓝[>] 0) (Icc a b) := by
    refine hU.congr ?_
    filter_upwards [self_mem_nhdsWithin] with η hη x _
    exact im_transform μ x hη
  have hcont : ∀ η : ℝ, 0 < η → Continuous fun x : ℝ => ∫ s, poisson η (s - x) ∂μ := by
    intro η hη
    have hc := continuous_poisson hη
    refine continuous_of_dominated (bound := fun _ => 1 / (Real.pi * η))
      (fun x => Continuous.aestronglyMeasurable (by fun_prop))
      (fun x => Eventually.of_forall fun s => ?_) (integrable_const _) (Eventually.of_forall fun s => by fun_prop)
    rw [Real.norm_of_nonneg (poisson_nonneg hη.le _)]
    exact poisson_le hη _
  have hf : ContinuousOn f (Icc a b) := by
    refine hU'.continuousOn (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hcont η hη).continuousOn
  have hf0 : ∀ x ∈ Icc a b, 0 ≤ f x := by
    intro x hx
    refine ge_of_tendsto (hU'.tendsto_at hx) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_nonneg fun s => poisson_nonneg (le_of_lt hη) _
  refine ⟨hf, hf0, ?_⟩
  have hatom : ∀ x ∈ Icc a b, μ {x} = 0 := by
    intro x hx
    have hlim : Tendsto (fun η : ℝ => Real.pi * (η * ∫ s, poisson η (s - x) ∂μ)) (𝓝[>] 0)
        (𝓝 (Real.pi * (0 * f x))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (hU'.tendsto_at hx)).const_mul _
    have hle : μ.real {x} ≤ Real.pi * (0 * f x) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      have hc := continuous_poisson hη
      have hi : Integrable (fun s => poisson η (s - x)) μ := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (1 / (Real.pi * η))
          (Eventually.of_forall fun s => ?_)
        rw [Real.norm_of_nonneg (poisson_nonneg hη.le _)]
        exact poisson_le hη _
      have h := setIntegral_le_integral (s := {x}) hi (Eventually.of_forall fun s => poisson_nonneg hη.le _)
      rw [integral_singleton, sub_self, smul_eq_mul] at h
      have e : Real.pi * (η * (μ.real {x} * poisson η 0)) = μ.real {x} := by
        unfold poisson
        field_simp
        ring
      rw [← e]
      gcongr
    rw [zero_mul, mul_zero] at hle
    exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  have hfi : IntegrableOn f (Icc a b) := hf.integrableOn_Icc
  have : IsFiniteMeasure ((volume.restrict (Icc a b)).withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  have htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x ∉ Icc a b, g x = 0) → ∫ x, g x ∂μ = ∫ x in Icc a b, g x * f x := by
    intro g hg hg0
    have hgc : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc hg0
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    refine tendsto_nhds_unique (tendsto_integral_mul μ hg hgc) ?_
    have h0 : ∀ η : ℝ, ∫ x, g x * ∫ s, poisson η (s - x) ∂μ = ∫ x in Icc a b, g x * ∫ s, poisson η (s - x) ∂μ :=
      fun η => (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hg0 x hx, zero_mul]).symm
    simp only [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * (‖f x‖ + 1)) ?_ ?_
      ((hfi.norm.add (integrable_const 1)).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hg.mul (hcont η hη)).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU' 1 one_pos] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul]
      refine mul_le_mul (hC x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC x))
      have h1 := norm_le_norm_add_norm_sub (f x) (∫ s, poisson η (s - x) ∂μ)
      have h2 := hη x hx
      rw [dist_eq_norm] at h2
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hU'.tendsto_at hx).const_mul _
  have hopen : ∀ V : Set ℝ, IsOpen V → V ⊆ Ioo a b →
      μ V = (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f x)) V := by
    intro V hV hVab
    have hne : Vᶜ.Nonempty := ⟨a, fun h => (hVab h).1.false⟩
    let g : ℕ → ℝ → ℝ := fun n x => min 1 (n * Metric.infDist x Vᶜ)
    have hg : ∀ n, Continuous (g n) := fun n =>
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hg1 : ∀ n x, ‖g n x‖ ≤ 1 := by
      intro n x
      have : 0 ≤ g n x := le_min zero_le_one (mul_nonneg n.cast_nonneg Metric.infDist_nonneg)
      rw [Real.norm_of_nonneg this]
      exact min_le_left _ _
    have hg0 : ∀ n, ∀ x ∉ V, g n x = 0 := by
      intro n x hx
      simp [g, Metric.infDist_zero_of_mem (show x ∈ Vᶜ from hx)]
    have hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (V.indicator 1 x)) := by
      intro x
      by_cases hx : x ∈ V
      · have hd : 0 < Metric.infDist x Vᶜ :=
          (hV.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not_intro hx)
        rw [indicator_of_mem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually_ge_atTop 1] with n hn
        exact (min_eq_left hn).symm
      · rw [indicator_of_notMem hx]
        exact tendsto_const_nhds.congr fun n => (hg0 n x hx).symm
    have h1 : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, V.indicator 1 x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hg n).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall (hg1 n)) (Eventually.of_forall hlim)
    have h2 : Tendsto (fun n => ∫ x in Icc a b, g n x * f x) atTop
        (𝓝 (∫ x in Icc a b, V.indicator 1 x * f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => (hg n).aestronglyMeasurable.mul hfi.aestronglyMeasurable) hfi.norm
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => (hlim x).mul_const _)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 n x)
    have h3 := tendsto_nhds_unique h1 (h2.congr fun n =>
      (htest (g n) (hg n) fun x hx => hg0 n x fun h => hx (Ioo_subset_Icc_self (hVab h))).symm)
    have h4 : (fun x => V.indicator 1 x * f x) = V.indicator f := by
      funext x
      by_cases hx : x ∈ V <;> simp [hx]
    rw [integral_indicator_one hV.measurableSet, h4, setIntegral_indicator hV.measurableSet,
      inter_eq_right.2 (hVab.trans Ioo_subset_Icc_self)] at h3
    rw [withDensity_apply _ hV.measurableSet, Measure.restrict_restrict_of_subset (hVab.trans Ioo_subset_Icc_self),
      ← ofReal_integral_eq_lintegral_ofReal (hfi.mono_set (hVab.trans Ioo_subset_Icc_self)), ← h3, ofReal_measureReal]
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    exact hf0 x (Ioo_subset_Icc_self (hVab hx))
  set ν := (volume.restrict (Icc a b)).withDensity fun x => ENNReal.ofReal (f x) with hν
  have hIoo : μ.restrict (Ioo a b) = ν.restrict (Ioo a b) := by
    have h : ∀ V : Set ℝ, IsOpen V → μ.restrict (Ioo a b) V = ν.restrict (Ioo a b) V := by
      intro V hV
      rw [Measure.restrict_apply hV.measurableSet, Measure.restrict_apply hV.measurableSet]
      exact hopen _ (hV.inter isOpen_Ioo) inter_subset_right
    exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen h (h _ isOpen_univ)
  have hνac : ν ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hν' : ν.restrict (Icc a b) = ν := by
    rw [hν, restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, inter_self]
  calc μ.restrict (Icc a b) = μ.restrict (Ioo a b) :=
        (Measure.restrict_congr_set (Ioo_ae_eq_Icc' (hatom a (left_mem_Icc.2 hab))
          (hatom b (right_mem_Icc.2 hab)))).symm
    _ = ν.restrict (Ioo a b) := hIoo
    _ = ν.restrict (Icc a b) :=
        Measure.restrict_congr_set (Ioo_ae_eq_Icc' (hνac (measure_singleton a)) (hνac (measure_singleton b)))
    _ = ν := hν'

end UnboundedSpectral.StieltjesInversion
