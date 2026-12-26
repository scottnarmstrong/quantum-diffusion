module

public import UnboundedSpectral.Proofs.StoneFormula.Measure
public import UnboundedSpectral.Proofs.SpectralMeasureUnique.Stieltjes
import UnboundedSpectral.Proofs.BorelCalculusMeasures.Resolvent
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Stone's formula for the difference of two finite measures

For finite measures `μ₁`, `μ₂` on `ℝ` with Stieltjes transforms `S₁`, `S₂`: if `(Im S₁ - Im S₂)(x + iη) / 4 → ℓ(x)` uniformly on
`[a, b]` as `η ↓ 0`, then `(∫ F dμ₁ - ∫ F dμ₂) / 4 = π⁻¹ ∫_{[a,b]} F ℓ` for every bounded Borel `F` vanishing off `[a, b]`.

Proof: the weak Stieltjes–Perron inversion `tendsto_integral_im_stieltjes` (`SpectralMeasureUnique`), applied to each measure,
and the uniform limit give the identity for continuous `F` vanishing off `[a, b]`; `η (Im S₁ - Im S₂)(a + iη) → 0` and
`η Im S(a + iη) → μ{a}` give equal atoms at the endpoints; `integral_sub_eq_of_test` extends to bounded Borel `F`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex

namespace UnboundedSpectral.StoneFormula

open SpectralMeasureUnique (stieltjes tendsto_integral_im_stieltjes)
open BorelCalculusMeasures (norm_inv_sub_le)

theorem im_line (x η : ℝ) : ((x : ℂ) + (η : ℂ) * I).im = η := by simp

theorem integrable_inv_sub_line (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun t : ℝ => ((t : ℂ) - ((x : ℂ) + (η : ℂ) * I))⁻¹) μ :=
  Integrable.of_bound (Complex.measurable_ofReal.sub_const _).inv.aestronglyMeasurable |η|⁻¹
    (Eventually.of_forall fun t => by
      simpa only [im_line] using norm_inv_sub_le (z := (x : ℂ) + (η : ℂ) * I) (by rwa [im_line]) t)

theorem continuous_stieltjes_line (μ : Measure ℝ) [IsFiniteMeasure μ] {η : ℝ} (hη : η ≠ 0) :
    Continuous fun x : ℝ => stieltjes μ ((x : ℂ) + (η : ℂ) * I) := by
  simp only [stieltjes]
  refine continuous_of_dominated (bound := fun _ => |η|⁻¹)
    (fun x => (integrable_inv_sub_line μ x hη).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun t => ?_) (integrable_const _) (Eventually.of_forall fun t => ?_)
  · simpa only [im_line] using norm_inv_sub_le (z := (x : ℂ) + (η : ℂ) * I) (by rwa [im_line]) t
  · refine Continuous.inv₀ (by fun_prop) fun x h => hη ?_
    simpa using congrArg Complex.im h

/-- The pointwise limit `η Im (t - a - iη)⁻¹ → 1_{a}(t)`. -/
theorem tendsto_mul_im_inv_sub (a t : ℝ) :
    Tendsto (fun η : ℝ => η * (((t : ℂ) - ((a : ℂ) + (η : ℂ) * I))⁻¹).im) (𝓝[>] 0)
      (𝓝 (({a} : Set ℝ).indicator 1 t)) := by
  by_cases ht : t = a
  · subst ht
    rw [indicator_of_mem (mem_singleton t), Pi.one_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hη)
    rw [sub_add_cancel_left, inv_neg, mul_inv, Complex.inv_I]
    simp only [mul_im, mul_neg, neg_neg, I_re, I_im, mul_zero, mul_one, ← ofReal_inv, ofReal_re, ofReal_im, add_zero]
    exact (mul_inv_cancel₀ (ne_of_gt hη)).symm
  · rw [indicator_of_notMem (by simpa using ht)]
    have hne : (t : ℂ) - ((a : ℂ) + ((0 : ℝ) : ℂ) * I) ≠ 0 := by
      simpa [sub_eq_zero] using ht
    have hc : ContinuousAt (fun η : ℝ => η * (((t : ℂ) - ((a : ℂ) + (η : ℂ) * I))⁻¹).im) 0 :=
      continuousAt_id.mul (Complex.continuous_im.continuousAt.comp ((ContinuousAt.inv₀ (by fun_prop) hne)))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `η Im S_μ(a + iη) → μ{a}` as `η ↓ 0`. -/
theorem tendsto_mul_im_stieltjes (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun η : ℝ => η * (stieltjes μ ((a : ℂ) + (η : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (μ.real {a})) := by
  rw [← integral_indicator_one (measurableSet_singleton a)]
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    ?_ ?_ (integrable_const 1) (Eventually.of_forall fun t => tendsto_mul_im_inv_sub a t))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hi := integrable_inv_sub_line μ a (ne_of_gt hη)
    rw [integral_const_mul, stieltjes, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
    rfl
  · exact Eventually.of_forall fun η => (aestronglyMeasurable_const.mul (Complex.continuous_im.comp_aestronglyMeasurable
      (Complex.measurable_ofReal.sub_const _).inv.aestronglyMeasurable))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine Eventually.of_forall fun t => ?_
    have hη0 : (0 : ℝ) < η := hη
    have h := norm_inv_sub_le (z := (a : ℂ) + (η : ℂ) * I) (by rw [im_line]; exact hη0.ne') t
    rw [im_line, abs_of_pos hη0] at h
    rw [norm_mul, Real.norm_of_nonneg hη0.le]
    calc η * ‖(((t : ℂ) - ((a : ℂ) + (η : ℂ) * I))⁻¹).im‖
        ≤ η * η⁻¹ := mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans h) hη0.le
      _ = 1 := mul_inv_cancel₀ hη0.ne'

/-- Integrals over `[a, b]` against a continuous `g` pass to a uniform limit. -/
theorem tendsto_setIntegral_mul_of_uniform {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) {D : ℝ → ℝ → ℝ}
    {ℓ : ℝ → ℝ} (hD : ∀ᶠ η in 𝓝[>] (0 : ℝ), ContinuousOn (D η) (Icc a b))
    (hU : TendstoUniformlyOn D ℓ (𝓝[>] 0) (Icc a b)) :
    Tendsto (fun η => ∫ x in Icc a b, g x * D η x) (𝓝[>] 0) (𝓝 (∫ x in Icc a b, g x * ℓ x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hU.continuousOn hD.frequently)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc a b))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Cg * (M + 1))
    (hD.mono fun η h => (hg.continuousOn.mul h).aestronglyMeasurable measurableSet_Icc) ?_ (integrable_const _)
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => (hU.tendsto_at hx).const_mul (g x)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos] with η hη
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
  have h1 := hη x hx
  rw [Real.dist_eq] at h1
  have h2 : ‖D η x‖ ≤ M + 1 := by
    have := hM x hx
    rw [Real.norm_eq_abs] at this ⊢
    have h3 := abs_sub_abs_le_abs_sub (D η x) (ℓ x)
    rw [abs_sub_comm (D η x)] at h3
    linarith
  rw [norm_mul]
  exact mul_le_mul (hCg x hx) h2 (norm_nonneg _) ((norm_nonneg _).trans (hCg x hx))

/-- The limit is continuous on `[a, b]`. -/
theorem continuousOn_of_tendstoUniformlyOn_stieltjes {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {a b : ℝ} {ℓ : ℝ → ℝ}
    (hU : TendstoUniformlyOn (fun (η : ℝ) (x : ℝ) => ((stieltjes μ₁ ((x : ℂ) + (η : ℂ) * I)).im -
      (stieltjes μ₂ ((x : ℂ) + (η : ℂ) * I)).im) / 4) ℓ (𝓝[>] 0) (Icc a b)) :
    ContinuousOn ℓ (Icc a b) := by
  refine hU.continuousOn (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (((Complex.continuous_im.comp (continuous_stieltjes_line μ₁ (ne_of_gt hη))).sub
    (Complex.continuous_im.comp (continuous_stieltjes_line μ₂ (ne_of_gt hη)))).div_const 4).continuousOn

/-- **Stone's formula for a difference of two finite measures.** -/
theorem stone_pair {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {a b : ℝ} {ℓ : ℝ → ℝ}
    (hU : TendstoUniformlyOn (fun (η : ℝ) (x : ℝ) => ((stieltjes μ₁ ((x : ℂ) + (η : ℂ) * I)).im -
      (stieltjes μ₂ ((x : ℂ) + (η : ℂ) * I)).im) / 4) ℓ (𝓝[>] 0) (Icc a b))
    {F : ℝ → ℂ} (hFm : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) (hF0 : ∀ x, x ∉ Icc a b → F x = 0) :
    (∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂) / 4 = ((Real.pi : ℝ) : ℂ)⁻¹ * ∫ x in Icc a b, F x * (ℓ x : ℂ) := by
  set D : ℝ → ℝ → ℝ := fun η x => ((stieltjes μ₁ ((x : ℂ) + (η : ℂ) * I)).im -
    (stieltjes μ₂ ((x : ℂ) + (η : ℂ) * I)).im) / 4 with hD
  have hDc : ∀ᶠ η in 𝓝[>] (0 : ℝ), ContinuousOn (D η) (Icc a b) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (((Complex.continuous_im.comp (continuous_stieltjes_line μ₁ (ne_of_gt hη))).sub
      (Complex.continuous_im.comp (continuous_stieltjes_line μ₂ (ne_of_gt hη)))).div_const 4).continuousOn
  have hℓ : ContinuousOn ℓ (Icc a b) := continuousOn_of_tendstoUniformlyOn_stieltjes hU
  rcases le_or_gt a b with hab | hab
  swap
  · have hF : F = 0 := funext fun x => hF0 x fun h => (h.1.trans h.2).not_gt hab
    simp [hF]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set w : ℝ → ℝ := fun x => 4 / Real.pi * ℓ (projIcc a b hab x) with hw_def
  have hw : Continuous w := continuous_const.mul
    (hℓ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc a b hab x).2)
  have hwℓ : ∀ x ∈ Icc a b, w x = 4 / Real.pi * ℓ x := fun x hx => by
    simp only [hw_def, projIcc_of_mem hab hx]
  have htest : ∀ g : ℝ → ℝ, Continuous g → (∀ x, x ∉ Icc a b → g x = 0) →
      ∫ x, g x ∂μ₁ - ∫ x, g x ∂μ₂ = ∫ x in Icc a b, g x * w x := by
    intro g hg hg0
    have hgc : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc hg0
    have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (η : ℝ), η ≠ 0 →
        Integrable (fun E : ℝ => g E * (stieltjes μ ((E : ℂ) + (η : ℂ) * I)).im / Real.pi) := by
      intro μ _ η hη
      refine ((hg.mul (Complex.continuous_im.comp (continuous_stieltjes_line μ hη))).div_const _
        ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun x hx => ?_)
      simp [hg0 x hx]
    have h3 := (tendsto_setIntegral_mul_of_uniform hg hDc hU).const_mul (4 / Real.pi)
    refine (tendsto_nhds_unique ((tendsto_integral_im_stieltjes μ₁ hg hgc).sub
      (tendsto_integral_im_stieltjes μ₂ hg hgc)) (h3.congr' ?_)).trans ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [← integral_sub (hint μ₁ η (ne_of_gt hη)) (hint μ₂ η (ne_of_gt hη)), ← integral_const_mul]
      symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) fun x hx => by simp [hg0 x hx]]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      simp only [hD]
      field_simp
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      simp only [hwℓ x hx]
      ring
  have hatom : ∀ c ∈ Icc a b, μ₁.real {c} = μ₂.real {c} := by
    intro c hc
    have hA : Tendsto (fun η => η * D η c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hU.tendsto_at hc)
    have hB : Tendsto (fun η => η * D η c) (𝓝[>] 0) (𝓝 ((μ₁.real {c} - μ₂.real {c}) / 4)) :=
      (((tendsto_mul_im_stieltjes μ₁ c).sub (tendsto_mul_im_stieltjes μ₂ c)).div_const 4).congr fun η => by
        simp only [hD]
        ring
    linarith [tendsto_nhds_unique hB hA]
  rw [integral_sub_eq_of_test hw htest (hatom a (left_mem_Icc.2 hab)) (hatom b (right_mem_Icc.2 hab)) hFm hC hF0,
    setIntegral_congr_fun measurableSet_Icc (g := fun x => (4 / (Real.pi : ℂ)) * (F x * (ℓ x : ℂ)))
      fun x hx => by simp only [hwℓ x hx]; push_cast; ring,
    integral_const_mul]
  have hpi' : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  field_simp

end UnboundedSpectral.StoneFormula
