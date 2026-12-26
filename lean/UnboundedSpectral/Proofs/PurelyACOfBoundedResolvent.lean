module

public import UnboundedSpectral.Statements.PurelyACOfBoundedResolvent
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.PurelyACCriterion
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Proof of the absolute continuity criterion by bounded boundary values

For `ψ ∈ S` with spectral measure `μ`, `Im⟪ψ, G(x + iη)ψ⟫ = ∫ η / ((s - x)² + η²) dμ(s) ≥ μ[x - η, x + η] / (2η)`. A bound
`C` on the left therefore gives `μ(B) ≤ C |B|` for every closed ball `B` with center in `[a, b]` and radius in `(0, 1]`. The
Besicovitch covering theorem covers a Lebesgue-null set `N ⊆ [a, b]` by such balls of arbitrarily small total length, so
`μ(N) = 0`. The criterion `PurelyACCriterion` on the total set `S` concludes.

The hypothesis `BorelCalculusMeasures.Stmt` is not used.
-/

public section

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ENNReal

namespace UnboundedSpectral.PurelyACOfBoundedResolvent

/-- An upper bound on the imaginary part of the Stieltjes transform at `x + iη` bounds the measure of the closed ball of
center `x` and radius `η`. -/
private theorem measureReal_closedBall_le (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {η C : ℝ} (hη : 0 < η)
    (h : (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im ≤ C) :
    μ.real (closedBall x η) ≤ C * (2 * η) := by
  have hi : Integrable (fun s : ℝ => ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹) μ := by
    refine Integrable.of_bound (by fun_prop) η⁻¹ (Eventually.of_forall fun s => ?_)
    rw [norm_inv]
    refine inv_anti₀ hη ?_
    have := Complex.abs_im_le_norm ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))
    simpa [abs_of_pos hη] using this
  have him : ∀ s : ℝ, (((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹).im = η / ((s - x) ^ 2 + η ^ 2) := by
    intro s
    have h1 : ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I)).re = s - x := by simp
    have h2 : ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I)).im = -η := by simp
    rw [Complex.inv_im, Complex.normSq_apply, h1, h2, neg_neg, neg_mul_neg, ← sq, ← sq]
  have hint : Integrable (fun s : ℝ => η / ((s - x) ^ 2 + η ^ 2)) μ :=
    hi.im.congr (Eventually.of_forall him)
  have heq : ∫ s, η / ((s - x) ^ 2 + η ^ 2) ∂μ
      = (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im := by
    have := integral_im hi
    simp only [RCLike.im_to_complex] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun s => (him s).symm)
  have hlow : μ.real (closedBall x η) * (1 / (2 * η)) ≤ ∫ s, η / ((s - x) ^ 2 + η ^ 2) ∂μ := by
    have h1 : ∫ _ in closedBall x η, 1 / (2 * η) ∂μ ≤ ∫ s in closedBall x η, η / ((s - x) ^ 2 + η ^ 2) ∂μ := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn measurableSet_closedBall
        fun s hs => ?_
      rw [mem_closedBall, Real.dist_eq] at hs
      have h2 : (s - x) ^ 2 ≤ η ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [setIntegral_const, smul_eq_mul] at h1
    exact h1.trans (setIntegral_le_integral hint (Eventually.of_forall fun s => by positivity))
  have h3 := (hlow.trans_eq heq).trans h
  rwa [mul_one_div, div_le_iff₀ (by positivity)] at h3

/-- A finite measure bounded by a multiple of Lebesgue measure on the small closed balls centered in `I` is absolutely
continuous on `I`. -/
private theorem restrict_absolutelyContinuous (μ : Measure ℝ) (I : Set ℝ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (h : ∀ x ∈ I, ∀ r ∈ Ioc (0 : ℝ) 1, μ (closedBall x r) ≤ C * volume (closedBall x r)) :
    μ.restrict I ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.restrict_apply hN]
  have hs0 : volume (N ∩ I) = 0 := measure_mono_null inter_subset_left hN0
  have hle : ∀ ε : ℝ≥0∞, ε ≠ 0 → μ (N ∩ I) ≤ C * ε := by
    intro ε hε
    obtain ⟨t, r, htc, hts, htr, hcov, hsum⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le volume hε (fun _ => Ioc (0 : ℝ) 1) (N ∩ I)
        fun x _ δ hδ => by
          have h0 : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
          exact ⟨min 1 (δ / 2), ⟨h0, min_le_left _ _⟩, h0, (min_le_right _ _).trans_lt (half_lt_self hδ)⟩
    rw [hs0, zero_add] at hsum
    calc μ (N ∩ I) ≤ μ (⋃ x ∈ t, closedBall x (r x)) := measure_mono hcov
      _ ≤ ∑' x : t, μ (closedBall (x : ℝ) (r x)) := measure_biUnion_le μ htc _
      _ ≤ ∑' x : t, C * volume (closedBall (x : ℝ) (r x)) :=
          ENNReal.tsum_le_tsum fun x => h x (hts x.2).2 _ (htr x x.2)
      _ = C * ∑' x : t, volume (closedBall (x : ℝ) (r x)) := ENNReal.tsum_mul_left
      _ ≤ C * ε := mul_le_mul_right hsum C
  have hlim : Tendsto (fun ε : ℝ≥0∞ => C * ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have := ENNReal.Tendsto.const_mul (a := C)
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ≥0∞)) (s := Ioi 0))) (Or.inr hC)
    rwa [mul_zero] at this
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hle ε (ne_of_gt hε)

/-- **The absolute continuity criterion by bounded boundary values**: if `Im⟪ψ, G(x + iη)ψ⟫` is bounded for `x ∈ [a, b]`,
`0 < η ≤ 1`, for every `ψ` in a total set, then the spectrum is purely absolutely continuous in `[a, b]`. -/
theorem proof : UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.PurelyACCriterion.Stmt →
    UnboundedSpectral.PurelyACOfBoundedResolvent.Stmt := by
  intro _ hCrit E _ _ _ A Φ hΦ G hG S hS a b hbd
  refine (((hCrit E A Φ hΦ (Icc a b) measurableSet_Icc).2 S hS).2) fun ψ hψ μ hμ => ?_
  obtain ⟨C, hC⟩ := hbd ψ hψ
  have := hμ.1
  refine restrict_absolutelyContinuous μ (Icc a b) (ENNReal.ofReal C) ENNReal.ofReal_ne_top fun x hx r hr => ?_
  have hz : ((x : ℂ) + (r : ℂ) * Complex.I).im ≠ 0 := by simpa using hr.1.ne'
  obtain ⟨hmem, heq⟩ := (hG _ hz).1 ψ
  have htr : ∫ s, ((s : ℂ) - ((x : ℂ) + (r : ℂ) * Complex.I))⁻¹ ∂μ
      = ⟪ψ, G ((x : ℂ) + (r : ℂ) * Complex.I) ψ⟫_ℂ := hμ.2 _ hz ⟨_, hmem⟩ heq
  have hball := measureReal_closedBall_le μ x hr.1 (C := C) (htr ▸ hC x hx r hr)
  have h2r : (0 : ℝ) ≤ 2 * r := by linarith [hr.1]
  rw [Real.volume_closedBall, ← ENNReal.ofReal_mul' h2r, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hball

end UnboundedSpectral.PurelyACOfBoundedResolvent
