module

public import QD.Defs.Observables.Laws
public import QD.Defs.M13.Solution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The Gaussian mixture `∫_I N(0, 2D(λ)) μ(dλ)`

proof of Theorem 1: "`∫_I e^{-q·D_M(λ)q} μ_ψ(dλ)`, the characteristic function of
`∫_I N(0, 2D_M(λ)) μ_ψ(dλ)`". For measurable `D` with positive semidefinite values, `s ↦ N(0, 2D(s))` is a Markov kernel
(Mathlib's `measurable_multivariateGaussian`), so `gaussianMixture μ I D` is its composition with `μ|_I`; its characteristic
function is `∫_I exp(-qᵗD(s)q) dμ` (`charFun_multivariateGaussian`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace QD.Lib.RandomTwo

variable {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- The kernel `s ↦ N(0, 2D(s))`. -/
noncomputable def mixKernel (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hD : Measurable D) : Kernel ℝ R3 :=
  ⟨fun s => multivariateGaussian 0 ((2 : ℝ) • D s), by
    have h1 : Measurable fun s : ℝ => ((0 : R3), (2 : ℝ) • D s) := measurable_const.prodMk (hD.const_smul (2 : ℝ))
    exact (measurable_multivariateGaussian (ι := Fin 3)).comp h1⟩

theorem mixKernel_apply (hD : Measurable D) (s : ℝ) : mixKernel D hD s = gaussianLaw 0 ((2 : ℝ) • D s) :=
  rfl

instance mixKernel.instIsMarkovKernel (hD : Measurable D) : IsMarkovKernel (mixKernel D hD) :=
  ⟨fun s => by rw [mixKernel_apply, gaussianLaw]; infer_instance⟩

theorem gaussianMixture_eq (hD : Measurable D) (μ : Measure ℝ) (I : Set ℝ) :
    gaussianMixture μ I D = mixKernel D hD ∘ₘ μ.restrict I :=
  rfl

theorem isProbabilityMeasure_gaussianMixture (hD : Measurable D) {μ : Measure ℝ} {I : Set ℝ}
    (hμ : IsProbabilityMeasure (μ.restrict I)) : IsProbabilityMeasure (gaussianMixture μ I D) := by
  rw [gaussianMixture_eq hD]
  infer_instance

/-- `charFun N(0, 2D) q = exp(-qᵗDq)` for positive semidefinite `D`. -/
theorem charFun_gaussianLaw_two {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (q : R3) :
    charFun (gaussianLaw 0 ((2 : ℝ) • A)) q = Complex.exp (-(quadForm A q : ℂ)) := by
  have h2 : ((2 : ℝ) • A).PosSemidef := hA.smul (by norm_num)
  rw [gaussianLaw, charFun_multivariateGaussian h2, quadForm]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  push_cast
  ring

/-- **The characteristic function of the Gaussian mixture**: `∫_I exp(-qᵗD(s)q) dμ(s)`. -/
theorem charFun_gaussianMixture (hD : Measurable D) (hpsd : ∀ s, (D s).PosSemidef) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (I : Set ℝ) (q : R3) :
    charFun (gaussianMixture μ I D) q = ∫ s in I, Complex.exp (-(quadForm (D s) q : ℂ)) ∂μ := by
  set κ := mixKernel D hD
  set f : R3 → ℂ := fun y => Complex.exp ((inner ℝ y q : ℂ) * Complex.I)
  have hf : Measurable f := by fun_prop
  have hfb : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    simp only [f, Complex.norm_exp]
    simp
  have hint : Integrable (fun p : ℝ × R3 => f p.2) (μ.restrict I ⊗ₘ κ) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1 (Eventually.of_forall fun p => hfb p.2)
  rw [gaussianMixture_eq hD, charFun_apply, ← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable, Measure.integral_compProd hint]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change ∫ y, f y ∂(κ s) = _
  rw [mixKernel_apply]
  beta_reduce
  rw [← charFun_gaussianLaw_two (hpsd s) q, charFun_apply]

end QD.Lib.RandomTwo
