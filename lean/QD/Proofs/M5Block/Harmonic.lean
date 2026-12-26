module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# The mean value inequality on the upper half-plane (Step 2 of Lemma 9.8)

Paper : compose with the Cayley map `w = i(1+w')/(1-w')`; the modulus to a positive power of a
holomorphic function without zeros is bounded at `w' = 0` by its mean on every circle (the logarithm is harmonic, then
Jensen's inequality for `exp`), and the radius increases to one by bounded convergence.
-/

@[expose] public section

open Real Complex Metric Filter Topology Set MeasureTheory

namespace QD.M5Block

/-- The Cayley map `w' ↦ i(1+w')/(1-w')` from the unit disk to the upper half-plane. -/
noncomputable def cay (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

lemma cay_zero : cay 0 = I := by simp [cay]

lemma im_cay_of_ne {z : ℂ} : (cay z).im = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [cay, Complex.div_im, Complex.sq_norm, div_sub_div_same]
  congr 1
  simp only [Complex.normSq_apply, mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
  ring

lemma im_cay_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (cay z).im := by
  rw [im_cay_of_ne]
  exact div_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _)

lemma im_cay_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cay z).im := by
  have hz1 : 1 - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hz
    exact lt_irrefl _ hz
  rw [im_cay_of_ne]
  exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.2 hz1)

lemma differentiableAt_cay {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ cay z := by
  unfold cay
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 hz.symm)

lemma circleMap_ne_one {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) : circleMap 0 1 θ ≠ 1 := by
  intro h
  simp only [circleMap, zero_add, ofReal_one, one_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hk
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, intCast_re, intCast_im,
    mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero] at him
  have hπ := Real.pi_pos
  have hk0 : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have a : (0 : ℤ) < k := by exact_mod_cast hk0
  have b : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

/-- The mean value inequality: `‖L i‖^p` is at most the average of `‖L‖^p` over the boundary images
`cay (e^{iθ})`, for `L` holomorphic and without zeros on the open upper half-plane, continuous and bounded on its closure. -/
theorem rpow_norm_le_boundary {L : ℂ → ℂ} {K p : ℝ} (hp : 0 < p)
    (hd : DifferentiableOn ℂ L {w | 0 < w.im}) (hc : ContinuousOn L {w | 0 ≤ w.im})
    (hne : ∀ w, 0 < w.im → L w ≠ 0) (hK : ∀ w, 0 ≤ w.im → ‖L w‖ ≤ K) :
    ‖L I‖ ^ p ≤ (2 * π)⁻¹ * ∫ θ in (0)..(2 * π), ‖L (cay (circleMap 0 1 θ))‖ ^ p := by
  set F : ℂ → ℂ := fun z => L (cay z) with hF
  have hcayd : DifferentiableOn ℂ cay (ball 0 1) := fun z hz => by
    have hz' : ‖z‖ < 1 := by simpa using hz
    refine (differentiableAt_cay ?_).differentiableWithinAt
    rintro rfl
    simp at hz'
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    hd.comp hcayd fun z hz => im_cay_pos (by simpa using hz)
  have hFa := hFd.analyticOnNhd isOpen_ball
  have hLI : 0 < ‖L I‖ := norm_pos_iff.2 (hne I (by simp))
  have hr : ∀ r ∈ Ioo (0 : ℝ) 1, ‖L I‖ ^ p ≤ circleAverage (fun z => ‖F z‖ ^ p) 0 r := by
    intro r ⟨hr0, hr1⟩
    have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
      closedBall_subset_ball (by rw [abs_of_pos hr0]; exact hr1)
    have hne' : ∀ u ∈ closedBall (0 : ℂ) |r|, F u ≠ 0 := fun u hu =>
      hne _ (im_cay_pos (by simpa using hsub hu))
    have hlog := (hFa.mono hsub).circleAverage_log_norm_of_ne_zero hne'
    have hF0 : F 0 = L I := by simp [hF, cay_zero]
    rw [hF0] at hlog
    set a := Real.log ‖L I‖
    have hcont : ContinuousOn F (sphere 0 |r|) := hFd.continuousOn.mono (sphere_subset_closedBall.trans hsub)
    have hpos : ∀ z ∈ sphere (0 : ℂ) |r|, 0 < ‖F z‖ := fun z hz =>
      norm_pos_iff.2 (hne' z (sphere_subset_closedBall hz))
    have hlogc : CircleIntegrable (fun z => Real.log ‖F z‖) 0 r :=
      ContinuousOn.circleIntegrable' (ContinuousOn.log hcont.norm fun z hz => (hpos z hz).ne')
    have hpowc : CircleIntegrable (fun z => ‖F z‖ ^ p) 0 r :=
      ContinuousOn.circleIntegrable' (hcont.norm.rpow_const fun z hz => Or.inl (hpos z hz).ne')
    set c₀ := Real.exp (a * p) * (1 - p * a)
    set c₁ := Real.exp (a * p) * p
    have hlowc : CircleIntegrable (fun z => c₁ • Real.log ‖F z‖) 0 r :=
      ContinuousOn.circleIntegrable' ((ContinuousOn.log hcont.norm fun z hz => (hpos z hz).ne').const_smul c₁)
    have havg : circleAverage (fun z => c₀ + c₁ • Real.log ‖F z‖) 0 r = Real.exp (a * p) := by
      rw [circleAverage_fun_add (circleIntegrable_const c₀ 0 r) hlowc, circleAverage_const,
        circleAverage_fun_smul, hlog, smul_eq_mul]
      ring
    rw [Real.rpow_def_of_pos hLI, ← havg]
    refine circleAverage_mono ((circleIntegrable_const c₀ 0 r).add hlowc) hpowc fun z hz => ?_
    rw [Real.rpow_def_of_pos (hpos z hz), smul_eq_mul]
    have h1 := Real.add_one_le_exp ((Real.log ‖F z‖ - a) * p)
    have h2 : Real.exp (Real.log ‖F z‖ * p) = Real.exp (a * p) * Real.exp ((Real.log ‖F z‖ - a) * p) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * p)).le
    refine le_trans (le_of_eq ?_) h3
    ring
  have hlim : Tendsto (fun r => circleAverage (fun z => ‖F z‖ ^ p) 0 r) (𝓝[<] 1)
      (𝓝 ((2 * π)⁻¹ * ∫ θ in (0)..(2 * π), ‖L (cay (circleMap 0 1 θ))‖ ^ p)) := by
    simp only [circleAverage_def, smul_eq_mul]
    refine Tendsto.const_mul _ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K ^ p) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      have hcm : Continuous fun θ => F (circleMap 0 r θ) :=
        hFd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => by
          simp [abs_of_pos hr.1, hr.2]
      exact (hcm.norm.rpow_const fun _ => Or.inr hp.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      refine Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (norm_nonneg _) (hK _ (im_cay_nonneg ?_)) hp.le
      rw [norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2.le
    · filter_upwards [Measure.ae_ne volume (2 * π)] with θ hθ hθm
      rw [Set.uIoc_of_le (by positivity)] at hθm
      have hz₁ : circleMap 0 1 θ ≠ 1 := circleMap_ne_one hθm.1 (lt_of_le_of_ne hθm.2 hθ)
      have hcw : ContinuousWithinAt F (closedBall 0 1) (circleMap 0 1 θ) :=
        (hc (cay (circleMap 0 1 θ)) (im_cay_nonneg (by simp))).comp
          (differentiableAt_cay hz₁).continuousAt.continuousWithinAt fun z hz =>
            im_cay_nonneg (by simpa using hz)
      have hcr : Continuous fun r : ℝ => circleMap 0 r θ := by
        unfold circleMap
        fun_prop
      have htend : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝[closedBall 0 1] (circleMap 0 1 θ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hcr.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
        simp [abs_of_pos hr.1, hr.2.le]
      exact ((hcw.tendsto.comp htend).norm).rpow_const (Or.inr hp.le)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hrr using hr r hrr

end QD.M5Block
