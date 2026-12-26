module

public import QD.Lib.RandomTwo.GaussMixture
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Second moments of the Gaussian mixture

proof of Theorem 1: the limit of the rescaled second moments is the second moment
`∫ |x|² d(∫_I N(0, 2D_M(λ)) μ_φ(dλ)) = 2 ∫_I Tr D_M(λ) μ_φ(dλ)`. A coordinate of `N(0, S)` has law `N(0, S_ii)`
(`measurePreserving_eval_multivariateGaussian`), so `∫ |x|² dN(0, S) = Tr S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace QD.Lib.RandomTwo

variable {S : Matrix (Fin 3) (Fin 3) ℝ}

theorem map_eval_gaussianLaw (hS : S.PosSemidef) (i : Fin 3) :
    (gaussianLaw 0 S).map (fun x : R3 => x i) = gaussianReal 0 (S i i).toNNReal := by
  have h := (measurePreserving_eval_multivariateGaussian (μ := (0 : R3)) hS (i := i)).map_eq
  simpa [gaussianLaw] using h

theorem integrable_coord_sq (hS : S.PosSemidef) (i : Fin 3) :
    Integrable (fun x : R3 => (x i) ^ 2) (gaussianLaw 0 S) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := (S i i).toNNReal) 2).integrable_sq
  rw [← map_eval_gaussianLaw hS i] at h
  exact h.comp_measurable (by fun_prop)

theorem integral_coord_sq (hS : S.PosSemidef) (i : Fin 3) :
    ∫ x : R3, (x i) ^ 2 ∂(gaussianLaw 0 S) = S i i := by
  have h1 : ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 (S i i).toNNReal) = S i i := by
    have h := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 (S i i).toNNReal) aemeasurable_id
      (by simp [integral_id_gaussianReal])
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hS.diag_nonneg] at h
    simpa using h.symm
  rw [← h1, ← map_eval_gaussianLaw hS i, integral_map (by fun_prop) (by fun_prop)]

/-- `∫ |x|² dN(0, S) = Tr S`. -/
theorem integral_norm_sq_gaussianLaw (hS : S.PosSemidef) : ∫ x : R3, ‖x‖ ^ 2 ∂(gaussianLaw 0 S) = S.trace := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => integrable_coord_sq hS i]
  simp_rw [integral_coord_sq hS]
  rfl

/-- **The second moment of the Gaussian mixture**: `∫ |x|² d(∫_I N(0, 2D) dμ) = ∫_I 2 Tr D dμ`, when it is integrable. -/
theorem integral_norm_sq_gaussianMixture {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D)
    (hpsd : ∀ s, (D s).PosSemidef) (μ : Measure ℝ) [IsFiniteMeasure μ] (I : Set ℝ)
    (hint : Integrable (fun x : R3 => ‖x‖ ^ 2) (gaussianMixture μ I D)) :
    ∫ x : R3, ‖x‖ ^ 2 ∂(gaussianMixture μ I D) = ∫ s in I, 2 * (D s).trace ∂μ := by
  set κ := mixKernel D hD
  have hm : AEStronglyMeasurable (fun x : R3 => ‖x‖ ^ 2) (κ ∘ₘ μ.restrict I) := by fun_prop
  rw [gaussianMixture_eq hD] at hint ⊢
  have hint2 := (Measure.integrable_compProd_snd_iff hm).2 hint
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop),
    Measure.integral_compProd hint2]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change ∫ x, ‖x‖ ^ 2 ∂(κ s) = _
  rw [mixKernel_apply, integral_norm_sq_gaussianLaw ((hpsd s).smul (by norm_num)), Matrix.trace_smul, smul_eq_mul]

end QD.Lib.RandomTwo
