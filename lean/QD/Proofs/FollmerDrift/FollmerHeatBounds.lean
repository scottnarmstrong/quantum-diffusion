module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerHeatEquation

/-!
# Bounds up to the initial time for bounded endpoint heat inputs

The spatial and time derivative estimates from the heat equation extend to time zero by
rescaling space and variance into interior times.

## Main results

* `contDiff_toReal_heatDensity_of_bounded`: bounded input is `C²` in space for `t < 1`.
* `continuousAt_toReal_heatDensity_of_bounded`: joint continuity for `t < 1`.
* `exists_bound_toReal_heatDensity_derivatives`: uniform bounds on `[0, T]`, `T < 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- Halving the remaining variance takes every preterminal time to an interior time. -/
private noncomputable def halfVarianceTime (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private theorem halfVarianceTime_mem {t : unitInterval} (ht : (t : ℝ) < 1) :
    (halfVarianceTime t : ℝ) ∈ Ioo 0 1 := by
  change 0 < ((t : ℝ) + 1) / 2 ∧ ((t : ℝ) + 1) / 2 < 1
  constructor <;> linarith [t.2.1]

private theorem heatDensity_eq_halfVarianceTime {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    (t : unitInterval) (w : (EuclideanSpace ℝ ι)) :
    QD.FollmerDrift.Endpoint.heatDensity f t w =
      QD.FollmerDrift.Endpoint.heatDensity (fun z => f (Real.sqrt 2 • z)) (halfVarianceTime t)
        ((Real.sqrt 2)⁻¹ • w) := by
  rw [QD.FollmerDrift.Endpoint.heatDensity_eq_lintegral_stdGaussian hf,
    QD.FollmerDrift.Endpoint.heatDensity_eq_lintegral_stdGaussian
      (f := fun z => f (Real.sqrt 2 • z))
      (hf.comp (measurable_const_smul (Real.sqrt 2)))]
  have hv : 2 * (1 - (halfVarianceTime t : ℝ)) = 1 - (t : ℝ) := by
    change 2 * (1 - (((t : ℝ) + 1) / 2)) = _
    ring
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hv]

private theorem lintegral_ne_top_of_bounded {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} {B : ℝ≥0}
    (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) : (∫⁻ z, f z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (by
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := stdGaussian (EuclideanSpace ℝ ι)) hB))

/-- The real endpoint heat density of a bounded Borel input is (C^2) in space throughout
the preterminal interval, including at time zero. -/
theorem contDiff_toReal_heatDensity_of_bounded {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {t : unitInterval} (ht : (t : ℝ) < 1) :
    ContDiff ℝ 2 (fun w => (QD.FollmerDrift.Endpoint.heatDensity f t w).toReal) := by
  let g := fun z : (EuclideanSpace ℝ ι) => f (Real.sqrt 2 • z)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hmass : (∫⁻ z, g z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ :=
    lintegral_ne_top_of_bounded (fun z => hB (Real.sqrt 2 • z))
  have hd := contDiff_toReal_heatDensity hg hmass (halfVarianceTime_mem ht)
  have heq : (fun w => (QD.FollmerDrift.Endpoint.heatDensity f t w).toReal) =
      (fun w => (QD.FollmerDrift.Endpoint.heatDensity g (halfVarianceTime t) w).toReal) ∘
        (fun w => (Real.sqrt 2)⁻¹ • w) :=
    funext fun w => congrArg ENNReal.toReal (heatDensity_eq_halfVarianceTime hf t w)
  rw [heq]
  exact hd.comp (((Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) :
    (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι))).contDiff

/-- The endpoint heat density of a bounded Borel input is jointly continuous in time
and space at every preterminal time, including time zero. -/
theorem continuousAt_toReal_heatDensity_of_bounded {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {p : unitInterval × (EuclideanSpace ℝ ι)} (ht : (p.1 : ℝ) < 1) :
    ContinuousAt (fun q : unitInterval × (EuclideanSpace ℝ ι) => (QD.FollmerDrift.Endpoint.heatDensity f q.1 q.2).toReal) p := by
  let g := fun z : (EuclideanSpace ℝ ι) => f (Real.sqrt 2 • z)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hmass : (∫⁻ z, g z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ :=
    lintegral_ne_top_of_bounded (fun z => hB (Real.sqrt 2 • z))
  have hc : Continuous halfVarianceTime := by
    unfold halfVarianceTime
    exact ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _
  let F := fun q : unitInterval × (EuclideanSpace ℝ ι) => (halfVarianceTime q.1, (Real.sqrt 2)⁻¹ • q.2)
  let S : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) := (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
  have hF : Continuous F :=
    (hc.comp continuous_fst).prodMk (S.continuous.comp continuous_snd)
  have hcont := (continuousAt_toReal_heatDensity hg hmass
    (p := F p) (halfVarianceTime_mem ht)).comp hF.continuousAt
  exact hcont.congr (.of_forall fun q => congrArg ENNReal.toReal
    (heatDensity_eq_halfVarianceTime hf q.1 q.2).symm)

private theorem derivWithin_heatDensity_eq_halfVarianceTime {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {t : unitInterval} (ht : (t : ℝ) < 1) (w : (EuclideanSpace ℝ ι)) :
    derivWithin (fun u => (QD.FollmerDrift.Endpoint.heatDensity f (projIcc 0 1 zero_le_one u) w).toReal)
      (Icc 0 1) (t : ℝ) =
      deriv (fun u => (QD.FollmerDrift.Endpoint.heatDensity (fun z => f (Real.sqrt 2 • z))
        (projIcc 0 1 zero_le_one u) ((Real.sqrt 2)⁻¹ • w)).toReal)
        (halfVarianceTime t : ℝ) * (1 / 2) := by
  let g := fun z : (EuclideanSpace ℝ ι) => f (Real.sqrt 2 • z)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hmass : (∫⁻ z, g z ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ :=
    lintegral_ne_top_of_bounded (fun z => hB (Real.sqrt 2 • z))
  let k := fun u : ℝ => (QD.FollmerDrift.Endpoint.heatDensity g (projIcc 0 1 zero_le_one u)
    ((Real.sqrt 2)⁻¹ • w)).toReal
  have hd : DifferentiableAt ℝ k (halfVarianceTime t : ℝ) :=
    (hasDerivAt_toReal_heatDensity hg hmass (halfVarianceTime_mem ht) _).differentiableAt
  have hdAff : HasDerivAt (fun u : ℝ => (u + 1) / 2) (1 / 2) (t : ℝ) :=
    ((hasDerivAt_id (t : ℝ)).add_const 1).div_const 2
  have hcomp : HasDerivAt (fun u => k ((u + 1) / 2))
      (deriv k (halfVarianceTime t : ℝ) * (1 / 2)) (t : ℝ) :=
    (hd.hasDerivAt.comp (t : ℝ) (h₂ := k) hdAff :
      HasDerivAt (k ∘ (fun u => (u + 1) / 2)) _ _)
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Icc zero_lt_one (t : ℝ) t.2)
  refine hcomp.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) t.2
  let s : unitInterval := ⟨u, hu⟩
  rw [projIcc_of_mem zero_le_one hu]
  have hp : projIcc 0 1 zero_le_one ((u + 1) / 2) = halfVarianceTime s :=
    projIcc_of_mem zero_le_one (halfVarianceTime s).2
  change _ = (QD.FollmerDrift.Endpoint.heatDensity g
    (projIcc 0 1 zero_le_one ((u + 1) / 2)) ((Real.sqrt 2)⁻¹ • w)).toReal
  rw [hp]
  exact congrArg ENNReal.toReal (heatDensity_eq_halfVarianceTime hf s w)

/-- The heat density of a bounded Borel input and its first two spatial derivatives and time
derivative are uniformly bounded for all spatial points and all times in ([0,T]), (T<1).
The time derivative is taken within the unit interval, so this includes the right derivative
at zero. -/
theorem exists_bound_toReal_heatDensity_derivatives {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ≥0} (hB : ∀ z, f z ≤ (B : ℝ≥0∞)) {T : ℝ} (hT : T < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : unitInterval) (w : (EuclideanSpace ℝ ι)), (t : ℝ) ≤ T →
      let h := fun y => (QD.FollmerDrift.Endpoint.heatDensity f t y).toReal
      ‖h w‖ ≤ C ∧ ‖fderiv ℝ h w‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 h w‖ ≤ C ∧
        ‖derivWithin
          (fun u => (QD.FollmerDrift.Endpoint.heatDensity f (projIcc 0 1 zero_le_one u) w).toReal)
          (Icc 0 1) (t : ℝ)‖ ≤ C := by
  let g := fun z : (EuclideanSpace ℝ ι) => f (Real.sqrt 2 • z)
  let S : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) := (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hgB (z : (EuclideanSpace ℝ ι)) : g z ≤ (B : ℝ≥0∞) := hB (Real.sqrt 2 • z)
  have hmass := lintegral_ne_top_of_bounded hgB
  obtain ⟨C, hC, hbound⟩ := exists_bound_toReal_heatDensity_derivatives_interior hg hgB
    (T := (T + 1) / 2) (by linarith)
  refine ⟨C, hC, fun t w htT => ?_⟩
  let h := fun y => (QD.FollmerDrift.Endpoint.heatDensity f t y).toReal
  let k := fun y => (QD.FollmerDrift.Endpoint.heatDensity g (halfVarianceTime t) y).toReal
  have ht : (halfVarianceTime t : ℝ) ∈ Ioo 0 1 := halfVarianceTime_mem (htT.trans_lt hT)
  have hheq : h = k ∘ S :=
    funext fun y => congrArg ENNReal.toReal (heatDensity_eq_halfVarianceTime hf t y)
  obtain ⟨hv, hd, hd2, hdt⟩ := hbound (halfVarianceTime t) (S w) ht.1 (by
    change ((t : ℝ) + 1) / 2 ≤ _
    linarith)
  have hS : ‖S‖ ≤ 1 := by
    have hroot : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hroot
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul hinv ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hdif : ContDiff ℝ 2 k := contDiff_toReal_heatDensity hg hmass ht
  change ‖h w‖ ≤ C ∧ ‖fderiv ℝ h w‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 h w‖ ≤ C ∧ _
  refine ⟨by rw [hheq]; exact hv, ?_, ?_, ?_⟩
  · rw [hheq, fderiv_comp w (hdif.differentiable (by norm_num) (S w)) S.differentiableAt,
      ContinuousLinearMap.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hd hS (norm_nonneg _) hC).trans_eq (mul_one _))
  · rw [hheq, S.iteratedFDeriv_comp_right hdif w (by norm_num)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hs : (∏ _ : Fin 2, ‖S‖) ≤ 1 := by
      rw [Fin.prod_univ_two]
      exact (mul_le_mul hS hS (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul hd2 hs (by positivity) hC).trans_eq (mul_one _)
  · rw [derivWithin_heatDensity_eq_halfVarianceTime hf hB (htT.trans_lt hT), norm_mul]
    exact (mul_le_mul hdt (by norm_num) (norm_nonneg _) hC).trans_eq (mul_one _)

end QD.FollmerDrift.Follmer
