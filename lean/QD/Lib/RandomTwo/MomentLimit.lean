module

public import QD.Lib.RandomTwo.ClauseTwo
public import QD.Lib.RandomTwo.GaussMoment
public import QD.Statements.Background.WeakMomentConvergence

/-!
# Step 3 of clause (iii): second moments from clause (ii) and fourth moments

proof of Theorem 1: "By clause (ii) applied to `φ/‖φ‖`, the measures `π^φ_s` converge weakly to
`∫_I N(0, 2D_M(λ)) μ_φ(dλ)`. By Step 2 the fourth moments of `π^φ_s` are bounded uniformly in `|s| ≥ 1`, so that `|x|²` is
uniformly integrable and the second moments converge" (`QD.WeakMomentConvergence.Stmt`, `p = 2`, `q = 4`, `f = |x|²`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped BoundedContinuousFunction

namespace QD.Lib.RandomTwo

open QD.Lib.PosMeasureSum

variable {M : ℕ}

theorem norm_smul_toE (r : ℝ) (x : Site) : ‖r⁻¹ • Site.toE x‖ = |r|⁻¹ * Site.norm x := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Site.norm]

theorem sq_norm_siteProjection_smul (c : ℂ) (v : Hil M) (x : Site) :
    ‖siteProjection M x (c • v)‖ ^ 2 = ‖c‖ ^ 2 * ‖siteProjection M x v‖ ^ 2 := by
  rw [map_smul, norm_smul, mul_pow]

/-- Finite fourth moments give finite second moments. -/
theorem summable_sq_of_four {v : Hil M}
    (h : Summable fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) :
    Summable fun x : Site => Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    ((summable_sq_norm_siteProjection v).add h)
  have h1 : Site.norm x ^ 2 ≤ 1 + Site.norm x ^ 4 := by nlinarith [sq_nonneg (Site.norm x ^ 2 - 1)]
  have h2 := sq_nonneg ‖siteProjection M x v‖
  nlinarith

/-- `∫ |y|² d(posMeasure v r) = r⁻² ∑_x |x|² ‖P_x v‖²` when the sum converges. -/
theorem integral_norm_sq_posMeasure {v : Hil M} {r : ℝ}
    (h : Summable fun x : Site => Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2) :
    ∫ y, ‖y‖ ^ 2 ∂posMeasure M v r = (r ^ 2)⁻¹ * ∑' x : Site, Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2 := by
  have e : ∀ x : Site, ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) * ENNReal.ofReal (‖r⁻¹ • Site.toE x‖ ^ 2) =
      ENNReal.ofReal ((r ^ 2)⁻¹ * (Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_smul_toE, mul_pow, inv_pow, sq_abs]
    congr 1
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg _) (by fun_prop),
    lintegral_posMeasure]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (h.mul_left _), ENNReal.toReal_ofReal
    (tsum_nonneg fun x => by positivity), tsum_mul_left]

/-- `∫⁻ |y|⁴ d(posMeasure v r) = r⁻⁴ ∑_x |x|⁴ ‖P_x v‖²` when the sum converges. -/
theorem lintegral_four_posMeasure {v : Hil M} {r : ℝ}
    (h : Summable fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ (4 : ℝ)) ∂posMeasure M v r =
      ENNReal.ofReal ((r ^ 4)⁻¹ * ∑' x : Site, Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) := by
  have e : ∀ x : Site, ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) * ENNReal.ofReal (‖r⁻¹ • Site.toE x‖ ^ (4 : ℝ)) =
      ENNReal.ofReal ((r ^ 4)⁻¹ * (Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2)) := by
    intro x
    have h4 : ‖r⁻¹ • Site.toE x‖ ^ (4 : ℝ) = ‖r⁻¹ • Site.toE x‖ ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast ‖r⁻¹ • Site.toE x‖ 4
    have h22 : (4 : ℕ) = 2 * 2 := rfl
    have hr4 : |r| ^ 4 = r ^ 4 := by rw [h22, pow_mul, sq_abs, ← pow_mul]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), h4, norm_smul_toE, mul_pow, inv_pow, hr4]
    congr 1
    ring
  rw [lintegral_posMeasure]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (h.mul_left _), tsum_mul_left]

/-- The spectral measure of `c φ` is `|c|² μ_φ`. -/
theorem isSpectralMeasureOfCalculus_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : (ℝ → ℂ) → E →L[ℂ] E} {φ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ φ μ) (c : ℂ) :
    IsSpectralMeasureOfCalculus Φ (c • φ) (ENNReal.ofReal (‖c‖ ^ 2) • μ) := by
  intro B hB
  rw [Measure.smul_apply, hμ B hB, smul_eq_mul, ← ENNReal.ofReal_mul (sq_nonneg _), map_smul, norm_smul, mul_pow]

instance comap_abs_atTop.instNeBot : (comap (fun t : ℝ => |t|) atTop).NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hs
  exact ⟨max N 0, by rw [abs_of_nonneg (le_max_right N 0)]; exact hN _ (le_max_left N 0)⟩

/-- **Step 3 of clause (iii)** (proof of Theorem 1), for one sample: from clause (ii) and the fourth-moment bound
`∑_x |x|⁴ ‖P_x e^{-isH}φ‖² ≤ C s²` for `|s| ≥ 1`, the second moments are finite and `|s|⁻¹ ∑_x |x|²‖P_x e^{-isH}φ‖²` tends
to `∫_I 2 Tr D dμ_φ`. -/
theorem moment_limit (hAlg : BorelCalculusAlgebra.Stmt) (hWMC : QD.WeakMomentConvergence.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {I : Set ℝ}
    (hI : MeasurableSet I) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDm : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    (hcl : ∀ ψ : Hil M, (∃ v : Hil M, Φ (I.indicator 1) v = ψ) → ‖ψ‖ = 1 →
      ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
        TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|)) (comap (fun t : ℝ => |t|) atTop)
          (gaussianMixture μ I D))
    (hunit : ∀ (t : ℝ) (ψ : Hil M), ‖evol Φ t ψ‖ = ‖ψ‖)
    {φ : Hil M} (hφ : ∃ v : Hil M, Φ (I.indicator 1) v = φ) {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ φ μ)
    {C : ℝ} (hfour : ∀ s : ℝ, 1 ≤ |s| →
      Summable (fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x (evol Φ s φ)‖ ^ 2) ∧
        ∑' x : Site, Site.norm x ^ 4 * ‖siteProjection M x (evol Φ s φ)‖ ^ 2 ≤ C * s ^ 2) :
    (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t φ) 0) ∧
      Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t φ) 0) (comap (fun t : ℝ => |t|) atTop)
        (𝓝 (∫ s in I, 2 * (D s).trace ∂μ)) := by
  have hev1 : ∀ᶠ t in comap (fun t : ℝ => |t|) atTop, 1 ≤ |t| := preimage_mem_comap (Ici_mem_atTop 1)
  have hsq0 : ∀ v : Hil M, (fun x : Site => Site.norm (x - 0) ^ 2 * ‖siteProjection M x v‖ ^ 2) =
      fun x => Site.norm x ^ 2 * ‖siteProjection M x v‖ ^ 2 := fun v => by simp only [sub_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [hev1] with t ht
    unfold HasFiniteSqDisplacement
    rw [hsq0]
    exact summable_sq_of_four (hfour t ht).1
  by_cases h0 : φ = 0
  · subst h0
    have hμ0 : μ = 0 := by
      ext B hB
      rw [hμ B hB, map_zero, norm_zero]
      simp
    have e : ∀ t, sqDisplacement M (evol Φ t 0) 0 = 0 := fun t => by simp [sqDisplacement]
    simp only [e, mul_zero, hμ0, Measure.restrict_zero, integral_zero_measure]
    exact tendsto_const_nhds
  obtain ⟨v, hv⟩ := hφ
  set c : ℝ := ‖φ‖ with hcdef
  have hc : 0 < c := norm_pos_iff.2 h0
  set k : ℂ := ((c⁻¹ : ℝ) : ℂ)
  have hk : ‖k‖ = c⁻¹ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  set u : Hil M := k • φ
  have hu : ‖u‖ = 1 := by rw [norm_smul, hk, inv_mul_cancel₀ hc.ne']
  have huv : Φ (I.indicator 1) (k • v) = u := by rw [map_smul, hv]
  set μ' := ENNReal.ofReal (‖k‖ ^ 2) • μ
  have hμ' : IsSpectralMeasureOfCalculus Φ u μ' := isSpectralMeasureOfCalculus_smul hμ k
  have hW := hcl u ⟨k • v, huv⟩ hu μ' hμ'
  rw [← huv] at hμ'
  obtain ⟨hres, huniv⟩ := spectralMeasure_restrict hAlg hΦ hI hμ'
  rw [huv, hu, one_pow, ENNReal.ofReal_one] at huniv
  have : IsFiniteMeasure μ' := ⟨by rw [huniv]; exact ENNReal.one_lt_top⟩
  have hIprob : IsProbabilityMeasure (μ'.restrict I) := ⟨by rw [hres, huniv]⟩
  have hν := isProbabilityMeasure_gaussianMixture hDm hIprob
  have hπ : ∀ t : ℝ, IsProbabilityMeasure (posMeasure M (evol Φ t u) (Real.sqrt |t|)) :=
    fun t => isProbabilityMeasure_posMeasure (by rw [hunit, hu]) _
  set π : ℝ → ProbabilityMeasure R3 := fun t => ⟨posMeasure M (evol Φ t u) (Real.sqrt |t|), hπ t⟩
  set ν : ProbabilityMeasure R3 := ⟨gaussianMixture μ' I D, hν⟩
  have hT : Tendsto π (comap (fun t : ℝ => |t|) atTop) (𝓝 ν) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f =>
      hW f f.continuous ⟨‖f‖, fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
  have hevol : ∀ t, evol Φ t u = k • evol Φ t φ := fun t => map_smul _ _ _
  have hPu : ∀ (t : ℝ) (x : Site), ‖siteProjection M x (evol Φ t u)‖ ^ 2 =
      (c ^ 2)⁻¹ * ‖siteProjection M x (evol Φ t φ)‖ ^ 2 := fun t x => by
    rw [hevol, sq_norm_siteProjection_smul, hk, inv_pow]
  have hs4 : ∀ t : ℝ, 1 ≤ |t| → Summable fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x (evol Φ t u)‖ ^ 2 :=
    fun t ht => by
      simp_rw [hPu t, mul_left_comm _ (c ^ 2)⁻¹]
      exact (hfour t ht).1.mul_left _
  have hsqrt4 : ∀ t : ℝ, Real.sqrt |t| ^ 4 = t ^ 2 := fun t => by
    have h22 : (4 : ℕ) = 2 * 2 := rfl
    rw [h22, pow_mul, Real.sq_sqrt (abs_nonneg t), sq_abs]
  have h4 : ∀ᶠ t in comap (fun t : ℝ => |t|) atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (4 : ℝ)) ∂(π t : Measure R3) ≤ ENNReal.ofReal ((c ^ 2)⁻¹ * C) := by
    filter_upwards [hev1] with t ht
    change ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (4 : ℝ)) ∂posMeasure M (evol Φ t u) (Real.sqrt |t|) ≤ _
    rw [lintegral_four_posMeasure (hs4 t ht)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hPu t, mul_left_comm _ (c ^ 2)⁻¹]
    rw [tsum_mul_left, hsqrt4]
    have ht2 : 0 < t ^ 2 := by
      have : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
      positivity
    have hb := (hfour t ht).2
    rw [inv_mul_le_iff₀ ht2]
    have hc2 : 0 < (c ^ 2)⁻¹ := by positivity
    nlinarith
  obtain ⟨hint, hlim⟩ := hWMC R3 ℝ (comap (fun t : ℝ => |t|) atTop) π ν hT 2 4 ((c ^ 2)⁻¹ * C)
    (by norm_num) (by norm_num) h4 (fun x => ‖x‖ ^ 2) 1 (by fun_prop) (fun x => by
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      have : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℕ) := by exact_mod_cast Real.rpow_natCast ‖x‖ 2
      rw [this]
      linarith)
  have hlimν : ∫ x, ‖x‖ ^ 2 ∂(ν : Measure R3) = (c ^ 2)⁻¹ * ∫ s in I, 2 * (D s).trace ∂μ := by
    change ∫ x, ‖x‖ ^ 2 ∂gaussianMixture μ' I D = _
    rw [integral_norm_sq_gaussianMixture hDm hpsd μ' I hint, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), hk, inv_pow, smul_eq_mul]
  rw [hlimν] at hlim
  have hlim2 := hlim.const_mul (c ^ 2)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [hev1] with t ht
  change c ^ 2 * ∫ x, ‖x‖ ^ 2 ∂posMeasure M (evol Φ t u) (Real.sqrt |t|) = _
  have hs2 : Summable fun x : Site => Site.norm x ^ 2 * ‖siteProjection M x (evol Φ t u)‖ ^ 2 :=
    summable_sq_of_four (hs4 t ht)
  rw [integral_norm_sq_posMeasure hs2, Real.sq_sqrt (abs_nonneg t), sqDisplacement, hsq0]
  simp_rw [hPu t, mul_left_comm _ (c ^ 2)⁻¹]
  rw [tsum_mul_left]
  field_simp

end QD.Lib.RandomTwo
