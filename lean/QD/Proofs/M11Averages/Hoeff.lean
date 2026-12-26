module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Lemma 16.10: the exponential bound for weighted sums of independent bounded variables (proof of Lemma 16.10)

"The exponential bound for independent bounded variables": for independent `X_k ∈ [0, b]` almost surely and weights `w_k ≥ 0`,
`P(∑ w_k(X_k - 𝔼X_k) ≥ ε) ≤ exp(-2ε²/(b²∑ w_k²))` (Hoeffding, `ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace QD.M11Averages

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Hoeffding's inequality for weighted sums.** -/
theorem hoeffding_weighted {ι : Type*} {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {b : ℝ} (hm : ∀ i, AEMeasurable (X i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 b) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, w i * (X i ω - μ[X i])} ≤ exp (-(2 * ε ^ 2) / (b ^ 2 * ∑ i ∈ s, w i ^ 2)) := by
  set Y : ι → Ω → ℝ := fun i ω => w i * X i ω with hY
  have hYm : ∀ i, AEMeasurable (Y i) μ := fun i => (hm i).const_mul _
  have hYb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 (w i * b) := fun i => by
    filter_upwards [hb i] with ω h
    exact ⟨mul_nonneg (hw i) h.1, mul_le_mul_of_nonneg_left h.2 (hw i)⟩
  have hsub : ∀ i ∈ s, HasSubgaussianMGF (fun ω => Y i ω - μ[Y i]) ((‖w i * b - 0‖₊ / 2) ^ 2) μ := fun i _ =>
    hasSubgaussianMGF_of_mem_Icc (hYm i) (hYb i)
  have hind' : iIndepFun (fun i => (fun x => w i * x - μ[Y i]) ∘ X i) μ :=
    hind.comp (fun i x => w i * x - μ[Y i]) fun i => (measurable_const.mul measurable_id).sub_const _
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hsub hε
  have e1 : ∀ i ω, w i * (X i ω - μ[X i]) = Y i ω - μ[Y i] := fun i ω => by
    simp only [hY]
    rw [integral_const_mul]
    ring
  have e2 : ((∑ i ∈ s, (‖w i * b - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = b ^ 2 / 4 * ∑ i ∈ s, w i ^ 2 := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  simp only [e1]
  rw [e2] at h
  refine h.trans (le_of_eq (congrArg exp ?_))
  rcases eq_or_ne (b ^ 2 * ∑ i ∈ s, w i ^ 2) 0 with h0 | h0
  · have : b ^ 2 / 4 * ∑ i ∈ s, w i ^ 2 = 0 := by linear_combination h0 / 4
    rw [this, h0]
    simp
  · field_simp
    ring

end QD.M11Averages
