module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lemma 8.19: the derivatives of `c ‖T Z‖²` for a real linear map `T`
-/

public section

open scoped InnerProductSpace

namespace QD.Column

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma contDiff_mul_normSq (T : E →L[ℝ] F) (c : ℝ) : ContDiff ℝ 2 fun Z => c * ‖T Z‖ ^ 2 :=
  contDiff_const.mul (T.contDiff.norm_sq ℝ)

lemma fderiv_mul_normSq (T : E →L[ℝ] F) (c : ℝ) :
    fderiv ℝ (fun Z => c * ‖T Z‖ ^ 2) = ((2 * c) • (ContinuousLinearMap.compL ℝ E F ℝ).flip T ∘L innerSL ℝ ∘L T) := by
  funext Z
  have h := (T.hasFDerivAt (x := Z)).norm_sq.const_mul c
  rw [h.fderiv]
  ext N
  change c * (2 • ⟪T Z, T N⟫_ℝ) = 2 * c * ⟪T Z, T N⟫_ℝ
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma fderiv_mul_normSq_apply (T : E →L[ℝ] F) (c : ℝ) (Z N : E) :
    fderiv ℝ (fun Z => c * ‖T Z‖ ^ 2) Z N = 2 * c * ⟪T Z, T N⟫_ℝ := by
  rw [fderiv_mul_normSq]
  rfl

lemma fderiv_fderiv_mul_normSq (T : E →L[ℝ] F) (c : ℝ) (Z N : E) :
    fderiv ℝ (fderiv ℝ (fun Z => c * ‖T Z‖ ^ 2)) Z N N = 2 * c * ‖T N‖ ^ 2 := by
  rw [fderiv_mul_normSq]
  change fderiv ℝ (⇑((2 * c) • ((ContinuousLinearMap.compL ℝ E F ℝ).flip T ∘L innerSL ℝ ∘L T))) Z N N = _
  rw [ContinuousLinearMap.fderiv]
  change 2 * c * ⟪T N, T N⟫_ℝ = 2 * c * ‖T N‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

end QD.Column
