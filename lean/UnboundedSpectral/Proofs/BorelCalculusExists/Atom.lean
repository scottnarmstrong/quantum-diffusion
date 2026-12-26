module

public import UnboundedSpectral.Proofs.BorelCalculusExists.BorelCircle
public import UnboundedSpectral.Proofs.BorelCalculusExists.Cayley
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The Cayley transform has no spectral mass at `1`

For a normal `T` and `y = (1 - T) v`, the spectral measure of `y` is `|1 - w|² ν v` (both are finite measures with the same
integrals of bounded continuous functions, since `(1 - T)† g(T) (1 - T) = (|1 - w|² g)(T)`); so it gives no mass to
`{w = 1}`. For the Cayley transform `U` of a self-adjoint `A`, `(1 - U)(A x + i x) = 2 i x`, so the vectors `(1 - U) v`
fill `dom A`, which is dense. The mass `ν x {1} = ⟪x, P x⟫`, with `P` the operator of the indicator of `{1}`, is continuous
in `x` and vanishes on a dense set, so it vanishes for every `x`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal ENNReal

namespace UnboundedSpectral.BorelCalculusExists

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Normal

variable {T : E →L[ℂ] E} (hT : IsStarNormal T)

/-- The density `|1 - w|²`. -/
noncomputable def oneSubDensity (T : E →L[ℂ] E) : _root_.spectrum ℂ T → ℝ≥0 := fun w => ‖1 - (w : ℂ)‖₊ ^ 2

omit [CompleteSpace E] in
lemma continuous_oneSubDensity : Continuous (oneSubDensity T) := by
  unfold oneSubDensity; fun_prop

lemma integral_specMeasure_one_sub (v : E) (f : C(_root_.spectrum ℂ T, ℝ)) :
    ∫ w, f w ∂(specMeasure hT ((1 - T) v)) = ∫ w, (oneSubDensity T w : ℝ) * f w ∂(specMeasure hT v) := by
  let k : C(_root_.spectrum ℂ T, ℂ) := 1 - (ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ T)
  have hk : cfcHom hT k = 1 - T := by
    simp only [k, map_sub, map_one, cfcHom_id]
  let g : C(_root_.spectrum ℂ T, ℝ) := ⟨fun w => (oneSubDensity T w : ℝ) * f w, by
    have := continuous_oneSubDensity (T := T); fun_prop⟩
  have hg : star k * ofRealCM _ f * k = ofRealCM _ g := by
    ext w
    change star (k w) * (f w : ℂ) * k w = (((oneSubDensity T w : ℝ) * f w : ℝ) : ℂ)
    have hkw : k w = 1 - (w : ℂ) := rfl
    have hn : star (1 - (w : ℂ)) * (1 - (w : ℂ)) = ((‖1 - (w : ℂ)‖ : ℂ)) ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hkw]
    simp only [oneSubDensity, NNReal.coe_pow, coe_nnnorm]
    push_cast
    linear_combination (f w : ℂ) * hn
  have hgv := integral_specMeasure_real hT v g
  change ∫ w, (oneSubDensity T w : ℝ) * f w ∂(specMeasure hT v) = _ at hgv
  rw [integral_specMeasure_real hT, hgv, ← hg, map_mul, map_mul, ← hk,
    map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

lemma specMeasure_one_sub_eq (v : E) :
    specMeasure hT ((1 - T) v) = (specMeasure hT v).withDensity (fun w => (oneSubDensity T w : ℝ≥0∞)) := by
  have hfin : IsFiniteMeasure ((specMeasure hT v).withDensity (fun w => (oneSubDensity T w : ℝ≥0∞))) := by
    refine isFiniteMeasure_withDensity ?_
    exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _
      (BoundedContinuousFunction.mkOfCompact ⟨oneSubDensity T, continuous_oneSubDensity⟩)).ne
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_withDensity_eq_integral_smul continuous_oneSubDensity.measurable]
  have h := integral_specMeasure_one_sub hT v f.toContinuousMap
  simp only [BoundedContinuousFunction.coe_toContinuousMap] at h
  rw [h]
  simp only [NNReal.smul_def, smul_eq_mul]

/-- `ν ((1 - T) v)` gives no mass to `{w = 1}`. -/
lemma specMeasure_one_sub_one (v : E) : specMeasure hT ((1 - T) v) {w | (w : ℂ) = 1} = 0 := by
  rw [specMeasure_one_sub_eq, withDensity_apply_eq_zero' continuous_oneSubDensity.measurable.coe_nnreal_ennreal.aemeasurable]
  convert measure_empty (μ := specMeasure hT v)
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h hw
  apply h
  simp [oneSubDensity, hw]

end Normal

section Cayley

variable {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)

lemma isStarNormal_cayley : IsStarNormal (cayley hA) :=
  Unitary.coe_isStarNormal ⟨cayley hA, cayley_mem_unitary hA⟩

/-- `(1 - U)(A x + i x) = 2 i x`. -/
lemma one_sub_cayley_apply (x : A.domain) :
    (1 - cayley hA) (A x + Complex.I • (x : E)) = (2 * Complex.I) • (x : E) := by
  rw [sub_apply, one_apply_eq_self, cayley_apply, two_mul, add_smul]
  abel

lemma exists_one_sub_cayley_apply (x : A.domain) : ∃ v, (1 - cayley hA) v = x := by
  refine ⟨(2 * Complex.I)⁻¹ • (A x + Complex.I • (x : E)), ?_⟩
  rw [map_smul, one_sub_cayley_apply, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

/-- The spectral measures of the Cayley transform give no mass to `{1}`. -/
theorem specMeasure_cayley_one (x : E) : specMeasure (isStarNormal_cayley hA) x {w | (w : ℂ) = 1} = 0 := by
  set hU := isStarNormal_cayley hA
  set S1 : Set (_root_.spectrum ℂ (cayley hA)) := {w | (w : ℂ) = 1}
  have hS1 : MeasurableSet S1 := (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  obtain ⟨P, hP⟩ := exists_op_integral_specMeasure hU (S1.indicator 1) (measurable_const.indicator hS1)
    ⟨1, norm_indicator_one_le S1⟩
  have hq : ∀ y, ⟪y, P y⟫_ℂ = (((specMeasure hU y).real S1 : ℝ) : ℂ) := fun y => by
    rw [hP, integral_indicator hS1, Pi.one_def, setIntegral_const, Complex.real_smul, mul_one]
  have hzero : (fun y => ⟪y, P y⟫_ℂ) = fun _ => 0 := by
    refine Continuous.ext_on hA.dense_domain (by fun_prop) continuous_const ?_
    intro y hy
    obtain ⟨v, hv⟩ := exists_one_sub_cayley_apply hA ⟨y, hy⟩
    have hv' : (1 - cayley hA) v = y := hv
    change ⟪y, P y⟫_ℂ = 0
    rw [hq]
    rw [← hv', measureReal_def, specMeasure_one_sub_one]
    simp
  have h1 : ⟪x, P x⟫_ℂ = 0 := congrFun hzero x
  rw [hq, Complex.ofReal_eq_zero] at h1
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h1

end Cayley

end UnboundedSpectral.BorelCalculusExists
