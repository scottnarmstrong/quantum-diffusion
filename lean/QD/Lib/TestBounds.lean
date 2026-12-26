module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Library: integrals of the derivatives of a smooth compactly supported test on `ℝ³`
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Metric

namespace QD.Lib.TestBounds

lemma integrable_pow_mul_iteratedFDeriv {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (p q : ℕ) : Integrable (fun v => ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_norm.pow p).mul
      ((hf.of_le (m := q) (by exact_mod_cast le_top)).continuous_iteratedFDeriv le_rfl).norm)
    ((hc.iteratedFDeriv q).norm.mul_left)

/-- For a test supported in `B(0, R)` whose `q`-th derivative is at most `B`, the `p`-th moment of that derivative is at most
`R³ (R^p B)` times the volume of the unit ball. -/
lemma integral_pow_mul_iteratedFDeriv_le_ball {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) {R B : ℝ}
    (hR : 0 ≤ R) (hs : tsupport f ⊆ closedBall 0 R) (p q : ℕ) (hb : ∀ v, ‖iteratedFDeriv ℝ q f v‖ ≤ B) :
    ∫ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖ ≤
      R ^ 3 * (R ^ p * B) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ((subset_tsupport f).trans hs)
  have hle : ∀ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖ ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun _ => R ^ p * B) v := by
    intro v
    by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
    · rw [Set.indicator_of_mem hv]
      rw [mem_closedBall_zero_iff] at hv
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv p) (hb v) (norm_nonneg _) (pow_nonneg hR _)
    · have h0 : iteratedFDeriv ℝ q f v = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hv (hs (tsupport_iteratedFDeriv_subset q h))
      rw [Set.indicator_of_notMem hv, h0, norm_zero, mul_zero]
  have hint : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator (fun _ => R ^ p * B)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  refine (integral_mono (integrable_pow_mul_iteratedFDeriv hf hc p q) hint hle).trans (le_of_eq ?_)
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul,
    Measure.addHaar_real_closedBall' volume (0 : EuclideanSpace ℝ (Fin 3)) hR, finrank_euclideanSpace_fin]
  ring

lemma integrable_inv_one_add_norm_pow {n : ℕ} (hn : 3 < n) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) => ((1 + ‖v‖) ^ n)⁻¹) := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (r := n) (by simpa using hn)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  change (1 + ‖v‖) ^ (-(n : ℝ)) = _
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

end QD.Lib.TestBounds
