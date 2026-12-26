module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.FollmerBrownian
public import QD.Proofs.FollmerDrift.FoellmerInnovation
import QD.Proofs.FollmerDrift.FoellmerIncrementTest
import QD.Proofs.FollmerDrift.FollmerTruncation
import QD.Proofs.FollmerDrift.FollmerEnergyApprox

@[expose] public section

open MeasureTheory ProbabilityTheory QD.FollmerDrift.Wiener QD.FollmerDrift.Endpoint QD.FollmerDrift.BridgeLift QD.FollmerDrift.Follmer
open scoped ENNReal NNReal Topology
open Filter Set

namespace QD.FollmerDrift.Lit.Foellmer

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ≥0∞}

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

private noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private theorem interior_window {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : (v : ℝ) < 1) :
    Icc u v ⊆ Ioo (0 : unitInterval) 1 := fun _ hr =>
  mem_unitInterval_Ioo_iff.2 ⟨hu.trans_le hr.1, lt_of_le_of_lt hr.2 hv⟩

private theorem tendsto_driftIntegral (hf : IsEndpointDensity f) {g : ℕ → V ι → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (huv : u ≤ v) (hv : (v : ℝ) < 1)
    (w : WienerPath ι) :
    Tendsto (fun n => ∫ r in Ioc u v, driftProcess (g n) (hg n) w r) atTop
      (𝓝 (∫ r in Ioc u v, driftProcess f hf w r)) := by
  let graph : Icc u v → Ioo (0 : unitInterval) 1 × V ι :=
    fun r => (⟨r.1, interior_window hu hv r.2⟩, w r.1)
  have hgraph : Continuous graph :=
    (continuous_subtype_val.subtype_mk _).prodMk (w.continuous.comp continuous_subtype_val)
  have hcompact : IsCompact (range graph) := by
    let := isCompact_iff_compactSpace.mp (isCompact_Icc (a := u) (b := v))
    exact isCompact_range hgraph
  have hlocal := (tendstoLocallyUniformly_heatDensity_gradient_heatDrift hf hg hC hDom hlim).2.2
  have huniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcompact).1
    hlocal.tendstoLocallyUniformlyOn
  have hint {a : V ι → ℝ≥0∞} (ha : IsEndpointDensity a) :
      IntegrableOn (driftProcess a ha w) (Ioc u v) :=
    ((continuousOn_driftProcess ha w).mono (interior_window hu hv)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 huniform (ε / 2) (half_pos hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hint (hg n)) (hint hf)]
  have hbound := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure unitInterval)) (measure_lt_top _ (Ioc u v)) (C := ε / 2)
    (f := fun r => driftProcess (g n) (hg n) w r - driftProcess f hf w r) (by
      intro r hr
      have hr' : r ∈ Icc u v := Ioc_subset_Icc_self hr
      have h := hn (graph ⟨r, hr'⟩) (mem_range_self (⟨r, hr'⟩ : Icc u v))
      rw [dist_comm] at h
      simpa only [graph, dist_eq_norm, driftProcess_of_mem _ _ (interior_window hu hv hr')]
        using h.le)
  have hmass : (volume : Measure unitInterval).real (Ioc u v) ≤ 1 := by
    have huv' : (u : ℝ) ≤ v := huv
    rw [Measure.real, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv')]
    linarith [u.2.1, v.2.2]
  exact hbound.trans_lt <| (mul_le_mul_of_nonneg_left hmass (half_pos hε).le).trans_lt
    (by linarith)

private theorem tendsto_integral_tilt (hf : IsEndpointDensity f) {g : ℕ → V ι → ℝ≥0∞}
    (hg : ∀ n, IsEndpointDensity (g n)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hDom : ∀ n z, g n z ≤ C * f z) (hlim : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)))
    {F : ℕ → WienerPath ι → ℂ} {L : WienerPath ι → ℂ}
    (hF : ∀ n, Measurable (F n)) {M : ℝ} (hbound : ∀ n w, ‖F n w‖ ≤ M)
    (hconv : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (L w))) :
    Tendsto (fun n => ∫ w, F n w ∂(endpointTilt ι (g n))) atTop
      (𝓝 (∫ w, L w ∂(endpointTilt ι f))) := by
  let W := wienerMeasure ι
  have hweight {a : V ι → ℝ≥0∞} (ha : IsEndpointDensity a) :
      ∀ᵐ w ∂W, a (w 1) < ⊤ :=
    ae_lt_top (ha.measurable.comp measurable_eval_one) (by
      rw [← lintegral_map ha.measurable measurable_eval_one, map_eval_one_wienerMeasure,
        ha.lintegral_eq_one]
      exact ENNReal.one_ne_top)
  have hint : Integrable (fun w : WienerPath ι => (f (w 1)).toReal) W := by
    refine integrable_toReal_of_lintegral_ne_top
      (hf.measurable.comp measurable_eval_one).aemeasurable ?_
    rw [← lintegral_map hf.measurable measurable_eval_one, map_eval_one_wienerMeasure,
      hf.lintegral_eq_one]
    exact ENNReal.one_ne_top
  have hrewrite {a : V ι → ℝ≥0∞} (ha : IsEndpointDensity a) (K : WienerPath ι → ℂ) :
      (∫ w, K w ∂(endpointTilt ι a)) = ∫ w, ((a (w 1)).toReal : ℂ) * K w ∂W := by
    have hm : Measurable (fun w : WienerPath ι => a (w 1)) :=
      ha.measurable.comp measurable_eval_one
    simpa only [endpointTilt, Complex.real_smul] using
      (integral_withDensity_eq_integral_toReal_smul (g := K) hm (hweight ha))
  simp_rw [hrewrite (hg _), hrewrite hf]
  refine tendsto_integral_of_dominated_convergence
    (fun w => (C.toReal * M) * (f (w 1)).toReal)
    (fun n => ((Complex.continuous_ofReal.measurable.comp
      (((hg n).measurable.comp measurable_eval_one).ennreal_toReal)).mul
      (hF n)).aestronglyMeasurable) (hint.const_mul _) ?_ ?_
  · intro n
    filter_upwards [hweight hf] with w hw
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hw.ne) (hDom n (w 1))
    rw [ENNReal.toReal_mul] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_right_comm]
    exact mul_le_mul h (hbound n w) (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)
  · filter_upwards [hweight hf] with w hw
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ENNReal.tendsto_toReal hw.ne).comp (hlim (w 1)))).mul (hconv w)

private noncomputable def interiorTest (hf : IsEndpointDensity f) (u v : unitInterval)
    (G : WienerPath ι → ℝ) (θ : V ι) (w : WienerPath ι) : ℂ :=
  (G w : ℂ) * phase (inner ℝ (w v - w u - ∫ r in Ioc u v, driftProcess f hf w r) θ)

private theorem measurable_interiorTest (hf : IsEndpointDensity f) (u v : unitInterval)
    {G : WienerPath ι → ℝ} (hG : Measurable G) (θ : V ι) :
    Measurable (interiorTest hf u v G θ) := by
  have hI : Measurable (fun w : WienerPath ι => ∫ r in Ioc u v, driftProcess f hf w r) :=
    ((measurable_uncurry_driftProcess hf).stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc u v))).measurable
  have hX := ((continuous_eval_const v).measurable.sub
    (continuous_eval_const u).measurable).sub hI
  exact (Complex.continuous_ofReal.measurable.comp hG).mul
    (continuous_phase.measurable.comp ((continuous_id.inner continuous_const).measurable.comp hX))

/-- The compensated increment test on an interior interval for every endpoint density. -/
theorem integral_mul_exp_compensated_increment (hf : IsEndpointDensity f)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (huv : u ≤ v) (hv : (v : ℝ) < 1)
    {G : WienerPath ι → ℝ} (hG : Measurable[wienerFiltration ι u] G)
    (hGb : ∃ C, ∀ w, |G w| ≤ C) (θ : EuclideanSpace ℝ ι) :
    ∫ w, (G w : ℂ) * Complex.exp (((inner ℝ ((w v - w u) -
        ∫ r in Set.Ioc u v, driftProcess f hf w r) θ : ℝ) : ℂ) * Complex.I)
        ∂(endpointTilt ι f) =
      (∫ w, (G w : ℂ) ∂(endpointTilt ι f)) *
        Complex.exp (-((((v : ℝ) - u) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  obtain ⟨g, C, hC, hg, hgb, hDom, hlim⟩ := exists_bounded_endpointDensity_approx hf
  obtain ⟨M, hM⟩ := hGb
  have hG' := hG.mono ((wienerFiltration ι).le u) le_rfl
  have hGc := Complex.continuous_ofReal.measurable.comp hG'
  have hleft := tendsto_integral_tilt hf hg hC hDom hlim
    (F := fun n => interiorTest (hg n) u v G θ) (L := interiorTest hf u v G θ)
    (fun n => measurable_interiorTest (hg n) u v hG' θ)
    (fun n w => by
      simpa only [interiorTest, norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using hM w)
    (fun w => by
      have hI := tendsto_driftIntegral hf hg hC hDom hlim hu huv hv w
      have hin := (tendsto_const_nhds (x := w v - w u)).sub hI
      have hi := hin.inner (𝕜 := ℝ) (tendsto_const_nhds (x := θ))
      simpa only [interiorTest, Function.comp_apply] using
        (tendsto_const_nhds (x := (G w : ℂ))).mul (continuous_phase.continuousAt.tendsto.comp hi))
  let q := Complex.exp (-((((v : ℝ) - u) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ))
  have hright := (tendsto_integral_tilt hf hg hC hDom hlim
    (F := fun _ w => (G w : ℂ)) (L := fun w => (G w : ℂ)) (fun _ => hGc)
    (fun _ w => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hM w)
    (fun _ => tendsto_const_nhds)).mul_const q
  have heq (n : ℕ) : (∫ w, interiorTest (hg n) u v G θ w ∂(endpointTilt ι (g n))) =
      (∫ w, (G w : ℂ) ∂(endpointTilt ι (g n))) * q := by
    obtain ⟨B, hB⟩ := hgb n
    exact integral_mul_exp_compensated_increment_of_bounded (hg n) hB hu huv hv hG ⟨M, hM⟩ θ
  exact tendsto_nhds_unique hleft (hright.congr fun n => (heq n).symm)

private theorem interior_times {s t : unitInterval} (hst : s < t) :
    ∃ a b : ℕ → unitInterval, (∀ n, s ≤ a n ∧ 0 < (a n : ℝ) ∧ a n ≤ b n ∧ (b n : ℝ) < 1) ∧
      Tendsto a atTop (𝓝 s) ∧ Tendsto b atTop (𝓝 t) := by
  let d := fun n : ℕ => ((t : ℝ) - s) / ((n : ℝ) + 3)
  have hst' : (s : ℝ) < t := hst
  have hd (n : ℕ) : 0 < d n := div_pos (sub_pos.mpr hst') (by positivity)
  have h2d (n : ℕ) : 2 * d n ≤ (t : ℝ) - s := by
    dsimp [d]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hst'.le)]
  let a : ℕ → unitInterval := fun n => ⟨(s : ℝ) + d n,
    ⟨by linarith [s.2.1, hd n], by linarith [t.2.2, hd n, h2d n]⟩⟩
  let b : ℕ → unitInterval := fun n => ⟨(t : ℝ) - d n,
    ⟨by linarith [s.2.1, hd n, h2d n], by linarith [t.2.2, hd n]⟩⟩
  have hlim : Tendsto d atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((t : ℝ) - s) / ((n : ℝ) + 3)) atTop (𝓝 0)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 3).2 (tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ) - s))
  refine ⟨a, b, fun n => ?_, tendsto_subtype_rng.2 ?_, tendsto_subtype_rng.2 ?_⟩
  · change (s : ℝ) ≤ (s : ℝ) + d n ∧ 0 < (s : ℝ) + d n ∧
      (s : ℝ) + d n ≤ (t : ℝ) - d n ∧ (t : ℝ) - d n < 1
    exact ⟨by linarith [hd n], by linarith [hd n, s.2.1],
      by linarith [h2d n], by linarith [hd n, t.2.2]⟩
  · change Tendsto (fun n => (s : ℝ) + d n) atTop (𝓝 (s : ℝ))
    simpa only [add_zero] using tendsto_const_nhds.add hlim
  · change Tendsto (fun n => (t : ℝ) - d n) atTop (𝓝 (t : ℝ))
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim

/-- The innovation is Brownian relative to the augmented observation filtration. -/
theorem isBrownianMotion_innovationPath (hf : IsEndpointDensity f) :
    haveI := hf.isProbabilityMeasure_endpointTilt
    IsBrownianMotion (innovationPath f hf)
      (augmentedFiltration (wienerFiltration ι) (endpointTilt ι f)) (endpointTilt ι f) := by
  let := hf.isProbabilityMeasure_endpointTilt (ι := ι)
  apply IsBrownianMotion.of_integral_mul_exp_augmented
    (stronglyAdapted_innovationPath hf) (ae_innovationPath_apply_zero hf)
  intro s t hst G hG hGb θ
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨a, b, hab, ha, hb⟩ := interior_times hlt
  obtain ⟨M, hM⟩ := hGb
  let P := endpointTilt ι f
  let X := fun (r r' : unitInterval) (w : WienerPath ι) =>
    (G w : ℂ) * phase (inner ℝ (innovationPath f hf w r' - innovationPath f hf w r) θ)
  let q := fun (r r' : unitInterval) =>
    Complex.exp (-((((r' : ℝ) - r) * ‖θ‖ ^ 2 / 2 : ℝ) : ℂ))
  have heq (n : ℕ) : (∫ w, X (a n) (b n) w ∂P) = (∫ w, (G w : ℂ) ∂P) * q (a n) (b n) := by
    refine (integral_congr_ae ?_).trans
      (integral_mul_exp_compensated_increment hf (hab n).2.1 (hab n).2.2.1 (hab n).2.2.2
        (hG.mono ((wienerFiltration ι).mono (hab n).1) le_rfl) ⟨M, hM⟩ θ)
    filter_upwards [ae_innovationPath_sub hf] with w hw
    simp only [X, phase, hw _ _ (hab n).2.2.1]
  have hG' := Complex.continuous_ofReal.measurable.comp
    (hG.mono ((wienerFiltration ι).le s) le_rfl)
  have hm (r : unitInterval) : Measurable (fun w => innovationPath f hf w r) :=
    (continuous_eval_const r).measurable.comp (measurable_innovationPath hf)
  have hX (r r' : unitInterval) : Measurable (X r r') :=
    hG'.mul (continuous_phase.measurable.comp
      ((continuous_id.inner continuous_const).measurable.comp ((hm r').sub (hm r))))
  have hL := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n => X (a n) (b n)) (f := X s t) (fun _ => M)
    (fun n => (hX (a n) (b n)).aestronglyMeasurable)
    (integrable_const M) (fun n => ae_of_all _ fun w => by
      simpa only [X, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using hM w)
    (ae_of_all _ fun w => by
      have hpath (r : unitInterval) := (innovationPath f hf w).continuous.continuousAt (x := r)
      have hin := ((hpath t).tendsto.comp hb).sub ((hpath s).tendsto.comp ha)
      have hi := hin.inner (𝕜 := ℝ) (tendsto_const_nhds (x := θ))
      simpa only [X, Function.comp_apply] using
        (tendsto_const_nhds (x := (G w : ℂ))).mul (continuous_phase.continuousAt.tendsto.comp hi))
  have hq : Continuous (fun p : unitInterval × unitInterval => q p.1 p.2) := by
    dsimp only [q]
    fun_prop
  have hR := (hq.continuousAt.tendsto.comp (ha.prodMk_nhds hb)).const_mul
    (∫ w, (G w : ℂ) ∂P)
  exact tendsto_nhds_unique hL (hR.congr fun n => (heq n).symm)

end QD.FollmerDrift.Lit.Foellmer
