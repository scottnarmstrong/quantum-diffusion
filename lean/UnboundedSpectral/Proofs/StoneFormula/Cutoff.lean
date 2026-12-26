module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous cutoffs increasing to the indicator of an open interval

`cutoff a b n x = min 1 (n · dist(x, (a, b)ᶜ))` is continuous, takes values in `[0, 1]`, vanishes off `(a, b)` and tends to
the indicator of `(a, b)` pointwise; so integrals of `cutoff a b n • f` tend to the integral of `f` over `(a, b)` for bounded
`f` and a finite measure.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace UnboundedSpectral.StoneFormula

/-- The cutoff `min 1 (n · dist(x, (a, b)ᶜ))`. -/
noncomputable def cutoff (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (n * Metric.infDist x (Ioo a b)ᶜ)

theorem continuous_cutoff (a b : ℝ) (n : ℕ) : Continuous (cutoff a b n) :=
  continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))

theorem cutoff_nonneg (a b : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ cutoff a b n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)

theorem cutoff_le_one (a b : ℝ) (n : ℕ) (x : ℝ) : cutoff a b n x ≤ 1 :=
  min_le_left _ _

theorem cutoff_eq_zero {a b : ℝ} (n : ℕ) {x : ℝ} (hx : x ∉ Ioo a b) : cutoff a b n x = 0 := by
  rw [cutoff, Metric.infDist_zero_of_mem (show x ∈ (Ioo a b)ᶜ from hx), mul_zero, min_eq_right zero_le_one]

theorem tendsto_cutoff (a b x : ℝ) :
    Tendsto (fun n => cutoff a b n x) atTop (𝓝 ((Ioo a b).indicator 1 x)) := by
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx]
    have hd : 0 < Metric.infDist x (Ioo a b)ᶜ :=
      (isOpen_Ioo.isClosed_compl.notMem_iff_infDist_pos ⟨b, fun h => h.2.false⟩).1 (fun h => h hx)
    obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x (Ioo a b)ᶜ)⁻¹
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have h1 : 1 ≤ (n : ℝ) * Metric.infDist x (Ioo a b)ᶜ := by
      have : (Metric.infDist x (Ioo a b)ᶜ)⁻¹ ≤ n := hN.le.trans (Nat.cast_le.2 hn)
      calc (1 : ℝ) = (Metric.infDist x (Ioo a b)ᶜ)⁻¹ * Metric.infDist x (Ioo a b)ᶜ := (inv_mul_cancel₀ hd.ne').symm
        _ ≤ n * Metric.infDist x (Ioo a b)ᶜ := mul_le_mul_of_nonneg_right this hd.le
    exact (min_eq_left h1).symm
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr fun n => (cutoff_eq_zero n hx).symm

/-- Dominated convergence for the cutoffs: `∫ cutoff a b n • f dμ → ∫_{(a, b)} f dμ` for bounded `f` and finite `μ`. -/
theorem tendsto_integral_cutoff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
    [IsFiniteMeasure μ] (a b : ℝ) {f : ℝ → E} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, cutoff a b n x • f x ∂μ) atTop (𝓝 (∫ x in Ioo a b, f x ∂μ)) := by
  rw [← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((continuous_cutoff a b n).aestronglyMeasurable).smul hf) (integrable_const C)
    (fun n => hC.mono fun x hx => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg a b n x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one a b n x)).trans hx
  · have h := (tendsto_cutoff a b x).smul_const (f x)
    by_cases hx : x ∈ Ioo a b
    · simpa only [indicator_of_mem hx, Pi.one_apply, one_smul] using h
    · simpa only [indicator_of_notMem hx, zero_smul] using h

end UnboundedSpectral.StoneFormula
