module

public import QD.Defs.Observables.Laws
public import QD.Defs.M13.Solution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Library: mixtures of Gaussian laws with a common mean

For a measurable family `S(s)` of positive semidefinite `3 × 3` matrices, `s ↦ N(a, S(s))` is a Markov kernel; its composition
with a finite measure `ν` has mass `ν(ℝ)`, characteristic function `∫ e^{iq·a - q·S(s)q/2} dν(s)`, and absolute moments
`∫ (1 + |x|)^n ≤ ν(ℝ) (1 + |a| + √c)^n ∫ (1 + |y|)^n dN(0, Id)` when `ξᵀS(s)ξ ≤ c|ξ|²`. A function equal to `s ↦ N(a, S(s))`
almost everywhere gives the same `Measure.bind`.

Written for Proposition 22.3 (Definition 22.1, the mixture `Π_t` of Definition 22.1; Steps 4–6, proof of Proposition 22.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace QD.Lib.GaussKernel

variable {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ}

/-- The kernel `s ↦ N(a, S(s))`. -/
noncomputable def gaussKernel (a : R3) (S : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hS : Measurable S) : Kernel ℝ R3 :=
  ⟨fun s => gaussianLaw a (S s), by
    have h : Measurable fun s : ℝ => (a, S s) := measurable_const.prodMk hS
    exact (measurable_multivariateGaussian (ι := Fin 3)).comp h⟩

lemma gaussKernel_apply (a : R3) (hS : Measurable S) (s : ℝ) : gaussKernel a S hS s = gaussianLaw a (S s) :=
  rfl

instance isMarkovKernel_gaussKernel (a : R3) (hS : Measurable S) : IsMarkovKernel (gaussKernel a S hS) :=
  ⟨fun s => by rw [gaussKernel_apply, gaussianLaw]; infer_instance⟩

/-- A family equal to `s ↦ N(a, S(s))` almost everywhere has the same mixture. -/
lemma bind_eq_comp (a : R3) (hS : Measurable S) {ν : Measure ℝ} {f : ℝ → Measure R3}
    (hf : ∀ᵐ s ∂ν, f s = gaussianLaw a (S s)) : ν.bind f = gaussKernel a S hS ∘ₘ ν := by
  have h : f =ᵐ[ν] gaussKernel a S hS := hf.mono fun s hs => by rw [hs, gaussKernel_apply]
  rw [Measure.bind, Measure.bind, Measure.map_congr h]

lemma comp_univ (a : R3) (hS : Measurable S) (ν : Measure ℝ) : (gaussKernel a S hS ∘ₘ ν) Set.univ = ν Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp only [measure_univ, lintegral_const, one_mul]

/-- Integrals against the mixture of bounded measurable functions. -/
lemma integral_comp (a : R3) (hS : Measurable S) (ν : Measure ℝ) [IsFiniteMeasure ν] {f : R3 → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : ∫ x, f x ∂(gaussKernel a S hS ∘ₘ ν) = ∫ s, ∫ x, f x ∂(gaussianLaw a (S s)) ∂ν := by
  have hint : Integrable (fun p : ℝ × R3 => f p.2) (ν ⊗ₘ gaussKernel a S hS) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C (Filter.Eventually.of_forall fun p => hC p.2)
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    Measure.integral_compProd hint]
  rfl

/-- The characteristic function of the mixture. -/
lemma charFun_comp (a : R3) (hS : Measurable S) (hpsd : ∀ s, (S s).PosSemidef) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (q : R3) : charFun (gaussKernel a S hS ∘ₘ ν) q =
      ∫ s, Complex.exp (⟪q, a⟫ * Complex.I - (quadForm (S s) q : ℂ) / 2) ∂ν := by
  have hf : Measurable fun x : R3 => Complex.exp (⟪x, q⟫ * Complex.I) := by fun_prop
  have hb : ∀ x : R3, ‖Complex.exp (⟪x, q⟫ * Complex.I)‖ ≤ 1 := fun x => by
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply, integral_comp a hS ν hf hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  change charFun (multivariateGaussian a (S s)) q = _
  rw [charFun_multivariateGaussian (hpsd s)]
  unfold quadForm
  push_cast
  rfl

/-- `‖√S y‖² = yᵀSy`. -/
lemma norm_sqrt_sq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (y : R3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y‖ ^ 2 = quadForm A y := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A)) :=
    (CFC.sqrt_nonneg A).isSelfAdjoint.map _
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hA.nonneg, real_inner_comm, Matrix.inner_toEuclideanCLM]
  rfl

/-- The absolute moments of `N(a, A)` with `yᵀAy ≤ c|y|²`. -/
lemma lintegral_moment_le {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hAc : ∀ y : R3, quadForm A y ≤ c * ‖y‖ ^ 2) (a : R3) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ n) ∂(gaussianLaw a A) ≤
      ENNReal.ofReal ((1 + ‖a‖ + √c) ^ n) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ n) ∂(stdGaussian R3) := by
  rw [gaussianLaw, multivariateGaussian, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ n)
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y‖ ≤ √c * ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sqrt_sq hA, ← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul hc]
    exact Real.sqrt_le_sqrt (hAc y)
  have h2 := norm_add_le a (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y)
  have h3 : 0 ≤ √c := Real.sqrt_nonneg c
  have h4 : 0 ≤ ‖a‖ := norm_nonneg a
  have h5 : 0 ≤ ‖y‖ := norm_nonneg y
  have h6 : 0 ≤ (1 + ‖a‖) * ‖y‖ := by positivity
  have e : (1 + ‖a‖ + √c) * (1 + ‖y‖) = 1 + ‖a‖ + √c * ‖y‖ + (√c + (1 + ‖a‖) * ‖y‖) := by ring
  rw [e]
  linarith

/-- The absolute moments of the standard Gaussian are finite. -/
lemma lintegral_std_lt_top (n : ℕ) : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ n) ∂(stdGaussian R3) < ∞ := by
  have hm1 : MemLp (fun _ : R3 => (1 : ℝ)) n (stdGaussian R3) := memLp_const 1
  have hid : MemLp (id : R3 → R3) n (stdGaussian R3) := IsGaussian.memLp_id (stdGaussian R3) n (ENNReal.natCast_ne_top n)
  have hm2 : MemLp (fun y : R3 => ‖y‖) n (stdGaussian R3) := hid.norm
  have hm : MemLp (fun y : R3 => (1 + ‖y‖ : ℝ)) n (stdGaussian R3) := hm1.add hm2
  have hi := hm.integrable_norm_pow'
  have h2 : (fun y : R3 => ‖(1 + ‖y‖ : ℝ)‖ ^ n) = fun y => (1 + ‖y‖) ^ n := by
    funext y
    rw [Real.norm_of_nonneg (by positivity)]
  rw [h2] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The absolute moments of the mixture. -/
lemma lintegral_comp_moment_le (a : R3) (hS : Measurable S) (hpsd : ∀ s, (S s).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hSc : ∀ s, ∀ y : R3, quadForm (S s) y ≤ c * ‖y‖ ^ 2) (ν : Measure ℝ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ n) ∂(gaussKernel a S hS ∘ₘ ν) ≤
      ν Set.univ * (ENNReal.ofReal ((1 + ‖a‖ + √c) ^ n) *
        ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ n) ∂(stdGaussian R3)) := by
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
  calc ∫⁻ s, ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ n) ∂(gaussKernel a S hS s) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal ((1 + ‖a‖ + √c) ^ n) * ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ n) ∂(stdGaussian R3) ∂ν :=
        lintegral_mono fun s => lintegral_moment_le (hpsd s) hc (hSc s) a n
    _ = _ := by rw [lintegral_const, mul_comm]

end QD.Lib.GaussKernel
