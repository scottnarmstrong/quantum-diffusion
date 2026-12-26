module

public import QD.Lib.RandomTwo.GaussMoment

/-!
# Coupling two Gaussians through one standard Gaussian vector

proof of Theorem 3: "We couple the Gaussians at `λ` and at `E` through one standard
Gaussian vector". Mathlib's `multivariateGaussian m S` is the image of `stdGaussian` under `x ↦ m + √S x`, so for bounded
1-Lipschitz `f`, `|∫ f dN(m, S₁) - ∫ f dN(m, S₂)| ≤ ‖√S₁ - √S₂‖ ∫ |x| dγ ≤ 2 ‖√S₁ - √S₂‖` (`∫ |x|² dγ = 3`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo

theorem integrable_norm_sq_std : Integrable (fun x : R3 => ‖x‖ ^ 2) (stdGaussian R3) := by
  rw [← multivariateGaussian_zero_one]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ fun i _ => integrable_coord_sq Matrix.PosSemidef.one i

theorem integral_norm_le_std : ∫ x : R3, ‖x‖ ∂(stdGaussian R3) ≤ 2 := by
  have h3 : ∫ x : R3, ‖x‖ ^ 2 ∂(stdGaussian R3) = 3 := by
    rw [← multivariateGaussian_zero_one]
    have := integral_norm_sq_gaussianLaw (S := (1 : Matrix (Fin 3) (Fin 3) ℝ)) Matrix.PosSemidef.one
    rw [gaussianLaw, Matrix.trace_one, Fintype.card_fin] at this
    rw [this]
    norm_num
  have hint : Integrable (fun x : R3 => (1 + ‖x‖ ^ 2) / 2) (stdGaussian R3) :=
    ((integrable_const 1).add integrable_norm_sq_std).div_const 2
  calc ∫ x : R3, ‖x‖ ∂(stdGaussian R3) ≤ ∫ x : R3, (1 + ‖x‖ ^ 2) / 2 ∂(stdGaussian R3) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg x) hint
          (Filter.Eventually.of_forall fun x => by nlinarith [sq_nonneg (‖x‖ - 1)])
    _ = 2 := by
        rw [integral_div, integral_add (integrable_const 1) integrable_norm_sq_std, h3, integral_const,
          probReal_univ, one_smul]
        norm_num

/-- **Coupling**: two Gaussians with the same mean are close in the bounded-Lipschitz sense when their square roots are. -/
theorem abs_integral_gaussianLaw_sub_le {m : R3} {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ} {f : R3 → ℝ}
    (hf : LipschitzWith 1 f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂gaussianLaw m S₁ - ∫ x, f x ∂gaussianLaw m S₂| ≤
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁) - Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂)‖ := by
  set A₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)
  set A₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂)
  have hfc : Continuous f := hf.continuous
  have hg : ∀ A : R3 →L[ℝ] R3, Continuous fun x : R3 => m + A x := fun A => continuous_const.add A.continuous
  have hI : ∀ A : R3 →L[ℝ] R3, Integrable (fun x : R3 => f (m + A x)) (stdGaussian R3) := fun A =>
    Integrable.of_bound (hfc.comp (hg A)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have e : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, ∫ x, f x ∂gaussianLaw m S =
      ∫ x, f (m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∂(stdGaussian R3) := fun S => by
    rw [gaussianLaw, multivariateGaussian, integral_map (hg _).aemeasurable hfc.aestronglyMeasurable]
  rw [e, e, ← integral_sub (hI A₁) (hI A₂)]
  have h1 : Integrable (fun x : R3 => ‖x‖) (stdGaussian R3) :=
    (((integrable_const 1).add integrable_norm_sq_std).div_const 2).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_norm, Pi.add_apply]; nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x])
  have hn : Integrable (fun x : R3 => ‖A₁ - A₂‖ * ‖x‖) (stdGaussian R3) := h1.const_mul _
  calc |∫ x, (f (m + A₁ x) - f (m + A₂ x)) ∂(stdGaussian R3)|
      ≤ ∫ x, |f (m + A₁ x) - f (m + A₂ x)| ∂(stdGaussian R3) := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖A₁ - A₂‖ * ‖x‖ ∂(stdGaussian R3) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hn
          (Filter.Eventually.of_forall fun x => ?_)
        have h := hf.dist_le_mul (m + A₁ x) (m + A₂ x)
        rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub,
          ← sub_apply] at h
        exact h.trans ((A₁ - A₂).le_opNorm x)
    _ = ‖A₁ - A₂‖ * ∫ x, ‖x‖ ∂(stdGaussian R3) := integral_const_mul _ _
    _ ≤ ‖A₁ - A₂‖ * 2 := mul_le_mul_of_nonneg_left integral_norm_le_std (norm_nonneg _)
    _ = 2 * ‖A₁ - A₂‖ := mul_comm _ _

end QD.RandomLocal
