module

public import QD.Lib.HeatFlowBasics
public import QD.Lib.GaussKernel
public import QD.Defs.M16.Spread

/-!
# Library: the heat flow as a Gaussian integral, its Lipschitz bound, and integrals against the spread comparison

Proposition 21.1, §21.2 (`(e^{s∇·𝒟∇} f)(u) = ∫ f(u - y) N(0, 2s𝒟)(dy)`) and the proof of Proposition 22.2 (Step 3 of
Proposition 22.2: the main term is `∫ (e^{|t-ω/(r²δ)|∇·𝒟∇} f)(x₀/r) Γ(dω) = ∫ f dρ_t`):
* `∫ f(u - y) N(0, S)(dy) = ∫ f N(u, S)` (the standard Gaussian is symmetric);
* the heat flow of a bounded `L`-Lipschitz function is `L`-Lipschitz;
* `∫ f dρ_t = ∫ (e^{|t - ω/(r²δ)|∇·𝒟∇} f)(x₀/r) Γ(dω)` for bounded measurable `f`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace QD.Lib.HeatFlowGauss

open QD.Lib.HeatFlowBasics

/-- `∫ f(u - y) N(0, S)(dy) = ∫ f N(u, S)`. -/
theorem integral_sub_gaussianLaw (u : R3) (S : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f) :
    ∫ y, f (u - y) ∂gaussianLaw 0 S = ∫ x, f x ∂gaussianLaw u S := by
  rw [gaussianLaw, gaussianLaw, multivariateGaussian, multivariateGaussian]
  set L : R3 →L[ℝ] R3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hL : Measurable fun x : R3 => L x := L.continuous.measurable
  have h0 : Measurable fun x : R3 => 0 + L x := measurable_const.add hL
  have hu : Measurable fun x : R3 => u + L x := measurable_const.add hL
  have hfu : Measurable fun y : R3 => f (u - y) := hf.comp (measurable_const.sub measurable_id)
  rw [integral_map h0.aemeasurable hfu.aestronglyMeasurable,
    integral_map hu.aemeasurable hf.aestronglyMeasurable]
  have hneg := stdGaussian_map (E := R3) (LinearIsometryEquiv.neg ℝ)
  have hg : Measurable fun x : R3 => f (u + L x) := hf.comp hu
  conv_rhs => rw [← hneg]
  rw [integral_map (LinearIsometryEquiv.neg ℝ : R3 ≃ₗᵢ[ℝ] R3).continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_add, LinearIsometryEquiv.coe_neg, map_neg, sub_eq_add_neg]

/-- `(e^{s∇·D∇} f)(u) = ∫ f N(u, 2sD)`. -/
theorem heatFlow_eq_integral (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f) (s : ℝ) (u : R3) :
    heatFlow D f s u = ∫ x, f x ∂gaussianLaw u ((2 * s) • D) :=
  integral_sub_gaussianLaw u _ hf

/-- The heat flow of a bounded `L`-Lipschitz function is `L`-Lipschitz. -/
theorem abs_heatFlow_sub_le (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f) {C L : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hL : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (s : ℝ) (u u' : R3) :
    |heatFlow D f s u - heatFlow D f s u'| ≤ L * ‖u - u'‖ := by
  have hint : ∀ v : R3, Integrable (fun y => f (v - y)) (gaussianLaw 0 ((2 * s) • D)) := fun v =>
    Integrable.of_bound (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
  rw [heatFlow, heatFlow, ← integral_sub (hint u) (hint u'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L * ‖u - u'‖) (Filter.Eventually.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    refine (hL _ _).trans_eq ?_
    rw [sub_sub_sub_cancel_right]
  · simp

/-- **Integrals against the spread comparison**: `∫ f dρ_t = ∫ (e^{|t - ω/(r²δ)|∇·D∇} f)(x₀/r) Γ(dω)`. -/
theorem integral_spreadComparison {M : ℕ} (H : Mat M) (x₀ : Site) (l : ℕ) (E δ : ℝ) (ψ : Hil M) (χ : ℝ → ℝ)
    (Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (r t : ℝ) [IsFiniteMeasure (spreadLaw H x₀ l E δ ψ χ Y₀)] {f : R3 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t =
      ∫ u, heatFlow D f |t - u / (r ^ 2 * δ)| (r⁻¹ • Site.toE x₀) ∂spreadLaw H x₀ l E δ ψ χ Y₀ := by
  set S : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun u => (2 * |t - u / (r ^ 2 * δ)|) • D
  have hS : Measurable S := by
    refine Continuous.measurable ?_
    exact (continuous_const.mul (continuous_const.sub (continuous_id.div_const _)).abs).smul continuous_const
  have hbind : spreadComparison H x₀ l E δ ψ χ Y₀ D r t =
      QD.Lib.GaussKernel.gaussKernel (r⁻¹ • Site.toE x₀) S hS ∘ₘ spreadLaw H x₀ l E δ ψ χ Y₀ :=
    QD.Lib.GaussKernel.bind_eq_comp _ hS (Filter.Eventually.of_forall fun _ => rfl)
  have hc := QD.Lib.GaussKernel.integral_comp (r⁻¹ • Site.toE x₀) hS (spreadLaw H x₀ l E δ ψ χ Y₀)
    (f := fun x => (f x : ℂ)) (Complex.measurable_ofReal.comp hf) (C := C)
    (fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC x)
  rw [← hbind, integral_complex_ofReal] at hc
  have hc' : ((∫ x, f x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t : ℝ) : ℂ) =
      ((∫ u, ∫ x, f x ∂gaussianLaw (r⁻¹ • Site.toE x₀) (S u) ∂spreadLaw H x₀ l E δ ψ χ Y₀ : ℝ) : ℂ) := by
    rw [hc, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact integral_complex_ofReal
  rw [Complex.ofReal_injective hc']
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact (heatFlow_eq_integral D hf _ _).symm

/-- The heat flow along a continuous family of times is measurable. -/
theorem measurable_heatFlow_comp (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : Measurable f) (u : R3) {τ : ℝ → ℝ}
    (hτ : Continuous τ) : Measurable fun s => heatFlow D f (τ s) u := by
  have hS : Measurable fun s => (2 * τ s) • D := ((continuous_const.mul hτ).smul continuous_const).measurable
  have h := (hf.stronglyMeasurable.integral_kernel (κ := QD.Lib.GaussKernel.gaussKernel u _ hS)).measurable
  have he : (fun s => heatFlow D f (τ s) u) =
      fun s => ∫ y, f y ∂(QD.Lib.GaussKernel.gaussKernel u _ hS) s := funext fun s => heatFlow_eq_integral D hf _ _
  rw [he]
  exact h

end QD.Lib.HeatFlowGauss
