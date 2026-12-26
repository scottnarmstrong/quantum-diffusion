module

public import QD.Proofs.PDecay.Response
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Proposition 16.2: the transform of a smooth test

The transform of the test and its derivatives decay like `(1+|ξ|)^{-12}`, polynomially in the support radius
and the `C^{12}` norm.
-/

@[expose] public section

open scoped ContDiff Matrix Nat FourierTransform
open MeasureTheory Real Metric

namespace QD.PDecay

lemma integrable_pow_mul_iteratedFDeriv {f : E3 → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (p q : ℕ) :
    Integrable (fun v => ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_norm.pow p).mul
      ((hf.of_le (m := q) (by exact_mod_cast le_top)).continuous_iteratedFDeriv le_rfl).norm)
    ((hc.iteratedFDeriv q).norm.mul_left)

lemma integral_pow_mul_iteratedFDeriv_le {K Λ : ℝ} {f : E3 → ℂ} (h : IsTestFunctionWithin K f) (hΛ : 1 ≤ Λ)
    (hK : K ≤ Λ) {p q : ℕ} (hp : p ≤ 10) (hq : q ≤ 12) :
    ∫ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖ ≤ Λ ^ 14 * volume.real (closedBall (0 : E3) 1) := by
  obtain ⟨hf, hs, hb⟩ := h
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K) ((subset_tsupport f).trans hs)
  have hle : ∀ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖ ≤
      (closedBall (0 : E3) K).indicator (fun _ => K ^ p * K) v := by
    intro v
    by_cases hv : v ∈ closedBall (0 : E3) K
    · rw [Set.indicator_of_mem hv]
      rw [mem_closedBall_zero_iff] at hv
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv p) (hb q hq v) (norm_nonneg _) (pow_nonneg hK0 _)
    · have h0 : iteratedFDeriv ℝ q f v = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hv (hs (tsupport_iteratedFDeriv_subset q h))
      rw [Set.indicator_of_notMem hv, h0, norm_zero, mul_zero]
  have hint : Integrable ((closedBall (0 : E3) K).indicator (fun _ => K ^ p * K)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  refine (integral_mono (integrable_pow_mul_iteratedFDeriv hf hc p q) hint hle).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
    Measure.addHaar_real_closedBall' volume (0 : E3) hK0, finrank_euclideanSpace_fin]
  have h1 : K ^ 3 * (K ^ p * K) ≤ Λ ^ 14 := by
    rw [← pow_succ, ← pow_add]
    exact (pow_le_pow_left₀ hK0 hK _).trans (pow_le_pow_right₀ hΛ (by omega))
  calc K ^ 3 * volume.real (closedBall (0 : E3) 1) * (K ^ p * K)
      = K ^ 3 * (K ^ p * K) * volume.real (closedBall (0 : E3) 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 measureReal_nonneg

/-- The transform of a test: smoothness, decay of order twelve through ten derivatives, and inversion. -/
lemma exists_fourier_test_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℝ) (f : E3 → ℂ), IsTestFunctionWithin K f → ∀ Λ : ℝ, 1 ≤ Λ → K ≤ Λ →
      ContDiff ℝ ∞ (𝓕 f) ∧
      (∀ i ≤ 10, ∀ v : E3, ‖iteratedFDeriv ℝ i (𝓕 f) v‖ ≤ C * Λ ^ 14 * ((1 + ‖v‖) ^ 12)⁻¹) ∧
      response (𝓕 f) = f := by
  set V := volume.real (closedBall (0 : E3) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set B : ℝ := (2 * π) ^ 10 * 22 ^ 12 * 143 * V with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 ^ 12 * B, by positivity, fun K f h Λ hΛ hK => ?_⟩
  have hf := h.1
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K) ((subset_tsupport f).trans h.2.1)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hpow : ∀ n : ℕ, Integrable (fun v => ‖v‖ ^ n * ‖f v‖) := fun n => by
    simpa only [norm_iteratedFDeriv_zero] using integrable_pow_mul_iteratedFDeriv hf hc n 0
  have hsmooth : ContDiff ℝ ∞ (𝓕 f) := Real.contDiff_fourier (N := ⊤) fun n _ => hpow n
  have key : ∀ i ≤ 10, ∀ n ≤ 12, ∀ v : E3, ‖v‖ ^ n * ‖iteratedFDeriv ℝ i (𝓕 f) v‖ ≤ B * Λ ^ 14 := by
    intro i hi n hn v
    have := Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := f) (K := 10) (N := 12) (k := i) (n := n)
      (hf.of_le (by exact_mod_cast le_top)) (fun p q _ _ => integrable_pow_mul_iteratedFDeriv hf hc p q)
      (by exact_mod_cast hi) (by exact_mod_cast hn) v
    refine this.trans ?_
    have h2 : ∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range (n + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ≤ 143 * (Λ ^ 14 * V) := by
      have h3 : ∀ p ∈ Finset.range (i + 1) ×ˢ Finset.range (n + 1),
          ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ≤ Λ ^ 14 * V := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        exact integral_pow_mul_iteratedFDeriv_le h hΛ hK (by omega) (by omega)
      refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul]
      gcongr
      exact_mod_cast Nat.mul_le_mul (show i + 1 ≤ 11 by omega) (show n + 1 ≤ 13 by omega)
    have h4 : (2 * π) ^ i ≤ (2 * π) ^ 10 := pow_le_pow_right₀ (by linarith only [pi_gt_three]) hi
    have h5 : (2 * (i : ℝ) + 2) ^ n ≤ 22 ^ 12 := by
      have : (2 * (i : ℝ) + 2) ≤ 22 := by
        have : (i : ℝ) ≤ 10 := by exact_mod_cast hi
        linarith only [this]
      exact (pow_le_pow_left₀ (by positivity) this n).trans (pow_le_pow_right₀ (by norm_num) hn)
    calc _ ≤ (2 * π) ^ 10 * 22 ^ 12 * (143 * (Λ ^ 14 * V)) := by gcongr
      _ = B * Λ ^ 14 := by
          rw [hB]
          ring
  have hbound : ∀ i ≤ 10, ∀ v : E3,
      ‖iteratedFDeriv ℝ i (𝓕 f) v‖ ≤ 2 ^ 12 * B * Λ ^ 14 * ((1 + ‖v‖) ^ 12)⁻¹ := by
    intro i hi v
    have h0 := key i hi 0 (Nat.zero_le _) v
    have h12 := key i hi 12 le_rfl v
    rw [pow_zero, one_mul] at h0
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖iteratedFDeriv ℝ i (𝓕 f) v‖ * (1 + ‖v‖) ^ 12
        ≤ ‖iteratedFDeriv ℝ i (𝓕 f) v‖ * (2 ^ 11 * (1 + ‖v‖ ^ 12)) :=
          mul_le_mul_of_nonneg_left (one_add_pow_le _ (norm_nonneg _) 11) (norm_nonneg _)
      _ = 2 ^ 11 * (‖iteratedFDeriv ℝ i (𝓕 f) v‖ + ‖v‖ ^ 12 * ‖iteratedFDeriv ℝ i (𝓕 f) v‖) := by ring
      _ ≤ 2 ^ 11 * (B * Λ ^ 14 + B * Λ ^ 14) := by gcongr
      _ = 2 ^ 12 * B * Λ ^ 14 := by ring
  refine ⟨hsmooth, hbound, ?_⟩
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have hFi : Integrable (𝓕 f) := by
    refine (integrable_weight.const_mul (2 ^ 12 * B * Λ ^ 14)).mono'
      hsmooth.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have h0 := hbound 0 (Nat.zero_le _) v
    rw [norm_iteratedFDeriv_zero] at h0
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))
  have hinv := hf.continuous.fourierInv_fourier_eq hfi hFi
  funext x
  rw [response_eq_fourier, ← fourierInv_eq_fourier_neg, hinv]

end QD.PDecay
