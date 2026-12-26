module

public import QD.Proofs.RandomLocal.IntegerScale

/-!
# Theorem 3: dilation from integer scales to real scales

Source: ("Dilation"). With `n² t' = r² t`, the filtered state and `Z_H` at `(r, t)` are
those at `(n, t')`; `π_t` at the scale `r` is the image of `π_{t'}` at the scale `n` under `x ↦ (n/r) x`, which maps
`N(x₀/n, 2|t'| D)` to `N(x₀/r, 2|t| D)` and multiplies `d_BL` by at most `n/r` (when `n ≥ r`) and the centred second moments by
`(n/r)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo QD.Lib.BLDistance

variable {M : ℕ}

theorem measurable_smul_R3 (c : ℝ) : Measurable fun y : R3 => c • y :=
  (continuous_const_smul c).measurable

theorem posMeasure_dilate (v : Hil M) {r n : ℝ} (hr : 0 < r) (hn : 0 < n) :
    posMeasure M v r = (posMeasure M v n).map fun y => (n / r) • y := by
  rw [posMeasure, posMeasure, Measure.map_sum (measurable_smul_R3 _).aemeasurable]
  congr 1
  funext x
  rw [Measure.map_smul, MeasureTheory.Measure.map_dirac' (measurable_smul_R3 _), smul_smul]
  · congr 3
    field_simp
  · exact (measurable_smul_R3 _).aemeasurable

theorem filteredState_rescale (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ : ℝ) {r t n t' : ℝ}
    (h : r ^ 2 * t = n ^ 2 * t') (ψ : Hil M) : filteredState Φ χ E δ r t ψ = filteredState Φ χ E δ n t' ψ := by
  rw [filteredState, filteredState, h]

theorem positionLaw_rescale (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (E δ : ℝ) {r t n t' : ℝ} (hr : 0 < r)
    (hn : 0 < n) (h : r ^ 2 * t = n ^ 2 * t') (ψ : Hil M) :
    positionLaw Φ χ E δ r t ψ = (positionLaw Φ χ E δ n t' ψ).map fun y => (n / r) • y := by
  rw [positionLaw, positionLaw, Measure.map_smul, filteredState_rescale Φ χ E δ h, posMeasure_dilate _ hr hn]
  exact (measurable_smul_R3 _).aemeasurable

theorem gaussianLaw_rescale (m : R3) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) {c s s' : ℝ} (hc : 0 ≤ c)
    (hs' : 0 ≤ s') (h : c ^ 2 * s' = s) :
    (gaussianLaw m (s' • S)).map (fun y => c • y) = gaussianLaw (c • m) (s • S) := by
  have hs : 0 ≤ s := h ▸ by positivity
  have hsq : Real.sqrt s = c * Real.sqrt s' := by
    rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
  rw [gaussianLaw, gaussianLaw, multivariateGaussian, multivariateGaussian,
    Measure.map_map (measurable_smul_R3 c) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, smul_add, sqrt_smul_matrix hS hs, sqrt_smul_matrix hS hs', map_smul, hsq,
    smul_apply, smul_smul]

/-- Dilating both laws by `c ≥ 1` multiplies `d_BL` by at most `c`. -/
theorem dBL_map_smul_le {μ ν : Measure R3} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 1 ≤ c) :
    dBL (μ.map fun y => c • y) (ν.map fun y => c • y) ≤ c * dBL μ ν := by
  have hc0 : 0 < c := by linarith
  refine dBL_le fun f hb hf => ?_
  set g : R3 → ℝ := fun y => c⁻¹ * f (c • y)
  have hg1 : ∀ y, |g y| ≤ 1 := fun y => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hc0)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hc)).trans (hb _)
  have hgL : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc0),
      inv_mul_le_iff₀ hc0]
    have := hf.dist_le_mul (c • y) (c • y')
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc0] at this
    exact this
  have h := le_dBL (μ := μ) (ν := ν) hg1 hgL
  have e : ∀ ρ : Measure R3, ∫ y, f y ∂(ρ.map fun y => c • y) = c * ∫ y, g y ∂ρ := fun ρ => by
    rw [integral_map (measurable_smul_R3 c).aemeasurable hf.continuous.aestronglyMeasurable, integral_const_mul,
      ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  rw [e, e, ← mul_sub, abs_mul, abs_of_pos hc0]
  exact mul_le_mul_of_nonneg_left h hc0.le

/-- The centred second moments under dilation. -/
theorem secondMoment_rescale (Q D : Matrix (Fin 3) (Fin 3) ℝ) {z r n t t' : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : r ^ 2 * t = n ^ 2 * t') :
    matOpNorm ((r ^ 2 * z)⁻¹ • Q - (2 * |t|) • D) = (n / r) ^ 2 * matOpNorm ((n ^ 2 * z)⁻¹ • Q - (2 * |t'|) • D) := by
  have ht : |t| = (n / r) ^ 2 * |t'| := by
    have : t = (n / r) ^ 2 * t' := by field_simp; linarith
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have e : (r ^ 2 * z)⁻¹ • Q - (2 * |t|) • D = (n / r) ^ 2 • ((n ^ 2 * z)⁻¹ • Q - (2 * |t'|) • D) := by
    rw [smul_sub, smul_smul, smul_smul, ht]
    by_cases hz : z = 0
    · simp only [hz, mul_zero, inv_zero, zero_smul, zero_sub]
      congr 2; ring
    · congr 2
      · field_simp
      · ring
  rw [e, matOpNorm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← matOpNorm]

end QD.RandomLocal
