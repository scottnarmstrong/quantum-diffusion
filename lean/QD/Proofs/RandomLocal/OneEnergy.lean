module

public import QD.Proofs.RandomLocal.Coupling
public import QD.Proofs.RandomLocal.LawMass
public import QD.Lib.BLDistance

/-!
# Theorem 3, one energy: the mixture against one Gaussian, and the bounded-Lipschitz distance

proof of Theorem 3 (4.6): "We couple the Gaussians at `λ` and at `E` through one standard
Gaussian vector." For a probability mixture `c ∫ N(m, S(λ)) ν(dλ)` with `2‖√S(λ) - √S₀‖ ≤ η` for `ν`-almost every `λ`, the
integral of a bounded `1`-Lipschitz `f` differs from `∫ f dN(m, S₀)` by at most `η` (`abs_integral_gaussianLaw_sub_le`). The
bounded-Lipschitz distance between probability measures controls every such test and satisfies the triangle inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo QD.Lib.BLDistance

theorem measurable_gaussianLaw' (m : R3) {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : Measurable S) :
    Measurable fun s => gaussianLaw m (S s) := by
  have h1 : Measurable fun s : ℝ => (m, S s) := measurable_const.prodMk hS
  exact (measurable_multivariateGaussian (ι := Fin 3)).comp h1

/-- Integrals of bounded measurable functions against a Gaussian mixture `ν.bind (λ ↦ N(m, S(λ)))`. -/
theorem integral_bind_gaussianLaw {ν : Measure ℝ} [IsFiniteMeasure ν] (m : R3) {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Measurable S) {f : R3 → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂(ν.bind fun s => gaussianLaw m (S s)) = ∫ s, ∫ x, f x ∂gaussianLaw m (S s) ∂ν := by
  let κ : ProbabilityTheory.Kernel ℝ R3 := ⟨fun s => gaussianLaw m (S s), measurable_gaussianLaw' m hS⟩
  have : IsMarkovKernel κ := ⟨fun s => by
    change IsProbabilityMeasure (multivariateGaussian m (S s))
    infer_instance⟩
  have hint : Integrable (fun p : ℝ × R3 => f p.2) (ν ⊗ₘ κ) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hb p.2)
  change ∫ x, f x ∂(κ ∘ₘ ν) = _
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hint]
  rfl

/-- **Coupling a mixture with one Gaussian.** -/
theorem abs_integral_mixture_sub_le {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ENNReal}
    (hprob : c * ν Set.univ = 1) (m : R3) {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hS : Measurable S)
    (S₀ : Matrix (Fin 3) (Fin 3) ℝ) {η : ℝ}
    (hη : ∀ᵐ s ∂ν, 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S s)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)‖ ≤ η)
    {f : R3 → ℝ} (hf : LipschitzWith 1 f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂(c • ν.bind fun s => gaussianLaw m (S s)) - ∫ x, f x ∂gaussianLaw m S₀| ≤ η := by
  set g : ℝ → ℝ := fun s => ∫ x, f x ∂gaussianLaw m (S s)
  set g₀ : ℝ := ∫ x, f x ∂gaussianLaw m S₀
  have hgm : Measurable g :=
    (hf.continuous.stronglyMeasurable.integral_kernel
      (κ := (⟨fun s => gaussianLaw m (S s), measurable_gaussianLaw' m hS⟩ : ProbabilityTheory.Kernel ℝ R3))).measurable
  have hP : ∀ S' : Matrix (Fin 3) (Fin 3) ℝ, |∫ x, f x ∂gaussianLaw m S'| ≤ 1 := fun S' => by
    have : IsProbabilityMeasure (gaussianLaw m S') := by rw [gaussianLaw]; infer_instance
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hb x
  have hgb : ∀ s, |g s - g₀| ≤ 2 := fun s => by
    have := hP (S s)
    have := hP S₀
    have := abs_sub (g s) g₀
    linarith
  have hint : Integrable (fun s => g s - g₀) ν :=
    Integrable.of_bound (hgm.sub measurable_const).aestronglyMeasurable 2
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hgb s)
  have hcr : c.toReal * ν.real Set.univ = 1 := by
    rw [measureReal_def, ← ENNReal.toReal_mul, hprob, ENNReal.toReal_one]
  have e1 : ∫ x, f x ∂(c • ν.bind fun s => gaussianLaw m (S s)) = c.toReal * ∫ s, (g s - g₀) ∂ν + g₀ := by
    rw [integral_smul_measure, integral_bind_gaussianLaw m hS hf.continuous.measurable hb,
      integral_sub (hint.add (integrable_const g₀) |>.congr (ae_of_all _ fun s => by simp)) (integrable_const g₀),
      integral_const]
    simp only [smul_eq_mul]
    change c.toReal * ∫ s, g s ∂ν = c.toReal * (∫ s, g s ∂ν - ν.real Set.univ * g₀) + g₀
    rw [mul_sub, ← mul_assoc, hcr, one_mul]
    ring
  rw [e1, add_sub_cancel_right, abs_mul, ENNReal.abs_toReal]
  have hη' : ∀ᵐ s ∂ν, |g s - g₀| ≤ η := hη.mono fun s hs =>
    (abs_integral_gaussianLaw_sub_le hf hb).trans hs
  calc c.toReal * |∫ s, (g s - g₀) ∂ν| ≤ c.toReal * ∫ s, η ∂ν :=
        mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
          (integral_mono_ae hint.abs (integrable_const η) hη')) ENNReal.toReal_nonneg
    _ = η := by rw [integral_const, smul_eq_mul, ← mul_assoc, hcr, one_mul]

end QD.RandomLocal
