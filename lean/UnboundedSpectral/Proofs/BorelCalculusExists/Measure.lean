module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# The spectral measures of a normal operator on its spectrum

For a normal operator `T` and a vector `x`, the functional `g ↦ re ⟪x, g(T) x⟫` on the real continuous functions on the
(compact) spectrum `σ(T)` is positive, since `g ≥ 0` gives `g(T) ≥ 0`. The Riesz–Markov–Kakutani theorem gives a finite
Borel measure `ν x` on `σ(T)` with `∫ g dν x = ⟪x, g(T) x⟫` for every complex continuous `g` (real and imaginary parts:
`g(T)` is self-adjoint for real `g`).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E} (hT : IsStarNormal T)

/-- Real continuous functions as complex ones. -/
noncomputable def ofRealCM (X : Type*) [TopologicalSpace X] : C(X, ℝ) →ₗ[ℝ] C(X, ℂ) where
  toFun g := ⟨fun x => (g x : ℂ), by fun_prop⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma ofRealCM_apply {X : Type*} [TopologicalSpace X] (g : C(X, ℝ)) (x : X) : ofRealCM X g x = (g x : ℂ) := rfl

/-- `⟪x, S x⟫` is real for a self-adjoint `S`. -/
lemma inner_self_apply_ofReal {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) (x : E) :
    ((RCLike.re ⟪x, S x⟫_ℂ : ℝ) : ℂ) = ⟪x, S x⟫_ℂ := by
  have h : conj ⟪x, S x⟫_ℂ = ⟪x, S x⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
  exact Complex.conj_eq_iff_re.mp h

lemma isSelfAdjoint_cfcHom_ofReal (g : C(spectrum ℂ T, ℝ)) : IsSelfAdjoint (cfcHom hT (ofRealCM _ g)) := by
  have h : star (ofRealCM (spectrum ℂ T) g) = ofRealCM (spectrum ℂ T) g := by
    ext w
    simp [ofRealCM_apply]
  rw [IsSelfAdjoint, ← map_star, h]

/-- The positive functional `g ↦ re ⟪x, g(T) x⟫` on `C_c(σ(T), ℝ)`. -/
noncomputable def specFunctional (x : E) : CompactlySupportedContinuousMap (spectrum ℂ T) ℝ →ₗ[ℝ] ℝ where
  toFun g := RCLike.re ⟪x, cfcHom hT (ofRealCM _ (g : C(spectrum ℂ T, ℝ))) x⟫_ℂ
  map_add' f g := by
    have : ((f + g : CompactlySupportedContinuousMap (spectrum ℂ T) ℝ) : C(spectrum ℂ T, ℝ)) =
      (f : C(spectrum ℂ T, ℝ)) + g := rfl
    rw [this, map_add, map_add, add_apply, inner_add_right, map_add]
  map_smul' r g := by
    have : ((r • g : CompactlySupportedContinuousMap (spectrum ℂ T) ℝ) : C(spectrum ℂ T, ℝ)) =
      r • (g : C(spectrum ℂ T, ℝ)) := rfl
    have h2 : ofRealCM (spectrum ℂ T) (r • (g : C(spectrum ℂ T, ℝ))) =
        (r : ℂ) • ofRealCM (spectrum ℂ T) (g : C(spectrum ℂ T, ℝ)) := by
      ext w; simp [ofRealCM_apply]
    rw [this, h2, map_smul, smul_apply, inner_smul_right]
    simp

lemma specFunctional_nonneg (x : E) (g : CompactlySupportedContinuousMap (spectrum ℂ T) ℝ) (hg : 0 ≤ g) :
    0 ≤ specFunctional hT x g := by
  have h0 : 0 ≤ ofRealCM (spectrum ℂ T) (g : C(spectrum ℂ T, ℝ)) := by
    intro w
    exact Complex.zero_le_real.mpr (hg w)
  have h1 := (cfcHom_nonneg_iff hT).mpr h0
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at h1
  exact h1.re_inner_nonneg_right x

/-- The spectral measure of `x` on `σ(T)`. -/
noncomputable def specMeasure (x : E) : Measure (spectrum ℂ T) :=
  RealRMK.rieszMeasure (PositiveLinearMap.mk₀ (specFunctional hT x) (specFunctional_nonneg hT x))

instance instIsFiniteMeasureSpecMeasure (x : E) : IsFiniteMeasure (specMeasure hT x) := by
  unfold specMeasure
  infer_instance

/-- `∫ g dν x = re ⟪x, g(T) x⟫` for real continuous `g`. -/
lemma integral_specMeasure_real (x : E) (g : C(spectrum ℂ T, ℝ)) :
    ∫ w, g w ∂(specMeasure hT x) = RCLike.re ⟪x, cfcHom hT (ofRealCM _ g) x⟫_ℂ := by
  have h := RealRMK.integral_rieszMeasure
    (PositiveLinearMap.mk₀ (specFunctional hT x) (specFunctional_nonneg hT x))
    (CompactlySupportedContinuousMap.continuousMapEquiv g)
  exact h

/-- `∫ g dν x = ⟪x, g(T) x⟫` for complex continuous `g`. -/
lemma integral_specMeasure (x : E) (g : C(spectrum ℂ T, ℂ)) :
    ∫ w, g w ∂(specMeasure hT x) = ⟪x, cfcHom hT g x⟫_ℂ := by
  let gr : C(spectrum ℂ T, ℝ) := ⟨fun w => (g w).re, by fun_prop⟩
  let gi : C(spectrum ℂ T, ℝ) := ⟨fun w => (g w).im, by fun_prop⟩
  have hg : g = ofRealCM _ gr + Complex.I • ofRealCM _ gi := by
    ext w
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ofRealCM_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hint : Integrable (fun w => g w) (specMeasure hT x) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr := integral_specMeasure_real hT x gr
  have hi := integral_specMeasure_real hT x gi
  have er := inner_self_apply_ofReal (isSelfAdjoint_cfcHom_ofReal hT gr) x
  have ei := inner_self_apply_ofReal (isSelfAdjoint_cfcHom_ofReal hT gi) x
  have hre : ∫ w, (g w).re ∂(specMeasure hT x) = (∫ w, g w ∂(specMeasure hT x)).re := integral_re hint
  have him : ∫ w, (g w).im ∂(specMeasure hT x) = (∫ w, g w ∂(specMeasure hT x)).im := integral_im hint
  apply Complex.ext
  · rw [← hre]
    change ∫ w, gr w ∂(specMeasure hT x) = _
    rw [hr]
    conv_rhs => rw [hg]
    rw [map_add, map_smul, add_apply, smul_apply, inner_add_right,
      inner_smul_right, Complex.add_re, ← ei]
    simp
  · rw [← him]
    change ∫ w, gi w ∂(specMeasure hT x) = _
    rw [hi]
    conv_rhs => rw [hg]
    rw [map_add, map_smul, add_apply, smul_apply, inner_add_right,
      inner_smul_right, Complex.add_im, ← er, ← ei]
    simp

/-- The mass of `ν x` is `‖x‖²`. -/
lemma specMeasure_real_univ (x : E) : (specMeasure hT x).real Set.univ = ‖x‖ ^ 2 := by
  have h := integral_specMeasure hT x 1
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  simp only [ContinuousMap.one_apply, integral_const] at h
  rw [Complex.real_smul, mul_one] at h
  have h2 := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using h2

end UnboundedSpectral.BorelCalculusExists
