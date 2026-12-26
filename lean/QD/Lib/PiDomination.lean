module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Library: domination of product measures, and Gaussian small-ball arithmetic

A finite product of measures each dominated by a multiple of a reference measure is dominated by the product of the multiples
times the product of the reference measures. A nondegenerate real Gaussian is dominated by its peak density times Lebesgue
measure. The elementary bound `(u²/v)^k / k! ≤ (e u²/(k v))^k` used after integrating the density over a complex ball.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QD.Lib.PiDomination

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Finite products of measures are monotone in the factors. -/
lemma pi_mono {μ ν : ∀ i, Measure (α i)} (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.pi_def, Measure.pi_def, toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  exact OuterMeasure.le_pi.2
    (fun t _ => (OuterMeasure.pi_pi_le _ t).trans (Finset.prod_le_prod fun i _ => h i (t i))) s

/-- If `μ i ≤ c i • ρ i` for every `i`, then `⊗ μ ≤ (∏ c) • ⊗ ρ`. -/
lemma pi_le_prod_smul_pi {μ ρ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (ρ i)] {c : ι → ℝ≥0}
    (h : ∀ i, μ i ≤ c i • ρ i) : Measure.pi μ ≤ (∏ i, (c i : ℝ≥0∞)) • Measure.pi ρ := by
  refine (pi_mono h).trans_eq (Measure.pi_eq fun t _ => ?_)
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

/-- A nondegenerate real Gaussian is dominated by its peak density times Lebesgue measure. -/
lemma gaussianReal_le_peak_smul_volume (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v ≤ (√(2 * Real.pi * v))⁻¹.toNNReal • (volume : Measure ℝ) := by
  have h : gaussianReal m v ≤ ENNReal.ofReal (√(2 * Real.pi * v))⁻¹ • (volume : Measure ℝ) := by
    rw [gaussianReal_of_var_ne_zero m hv, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  exact h

/-- The volume bound `(π v)^{-k} π^k u^{2k} / k!` is `(u²/v)^k / k!`, and it is at most `(e u² / (k v))^k`. -/
lemma ball_bound_arith {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v) (u : ℝ) :
    (Real.pi * v) ^ (-(k : ℤ)) * (Real.pi ^ k * u ^ (2 * k) / k.factorial) = (u ^ 2 / v) ^ k / k.factorial ∧
      (u ^ 2 / v) ^ k / k.factorial ≤ (Real.exp 1 * u ^ 2 / (k * v)) ^ k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rw [zpow_neg, zpow_natCast, mul_pow, div_pow, pow_mul u]
    field_simp
  · have h1 : (u ^ 2 / v) ^ k / k.factorial = (u ^ 2 / (k * v)) ^ k * ((k : ℝ) ^ k / k.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp
    have h2 : (Real.exp 1 * u ^ 2 / (k * v)) ^ k = (u ^ 2 / (k * v)) ^ k * Real.exp k := by
      rw [← Real.exp_one_pow k, ← mul_pow]
      congr 1
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k) (by positivity)

end QD.Lib.PiDomination
