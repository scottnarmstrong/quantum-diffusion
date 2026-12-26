module

public import QD.Defs.M7.Continuation
public import QD.Defs.M1.Shifted
public import QD.Defs.Model.Semicircle

/-!
# Library: reversal of the continuation, `h^{-2} = τ + η`, `‖1‖ ≤ 1`

General forms of helper lemmas that several proofs hold in special forms (`QD.Proofs.M1Majorization.continuation_transpose`,
`QD.Proofs.M6Rows.Kernel`, `QD.Proofs.M8Tail.Step1Trans`; `M6DistanceClaim/Zero.lean`'s `heightLength_rpow_neg_two`;
`M8Distances/CircLocApply.lean`'s `matOpNorm_one_le`), for Proposition 17.1:

* `isUnit_one_sub_transpose`, `continuation_transpose`: for `(cplx S)ᵀ = cplx S` and invertible `1 - τXS`, `1 - τXᵀS` is
  invertible (Sylvester) and `continuation S τ Xᵀ = (continuation S τ X)ᵀ` (push-through);
* `heightLength_rpow_neg_two`: `h^{-2} = τ + η` for `τ + η ≥ 0`;
* `matOpNorm_one_le`: `‖1‖ ≤ 1` (also for an empty index type).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.ContinuationReverse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `1 - τXᵀS` is invertible with `1 - τXS`, for symmetric `S`. -/
lemma isUnit_one_sub_transpose {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S) {τ : ℝ} {X : Matrix n n ℂ}
    (h : IsUnit (1 - (τ : ℂ) • (X * cplx S))) : IsUnit (1 - (τ : ℂ) • (Xᵀ * cplx S)) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  have e1 : (1 - (τ : ℂ) • (Xᵀ * cplx S)).det = (1 - (τ : ℂ) • (cplx S * Xᵀ)).det := by
    rw [← Matrix.smul_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]
  have e2 : 1 - (τ : ℂ) • (cplx S * Xᵀ) = (1 - (τ : ℂ) • (X * cplx S))ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hS]
  rw [e1, e2, Matrix.det_transpose]
  exact h

/-- Reversal transposes the continuation `𝒴 = (1 - τXS)⁻¹X`, for symmetric `S`. -/
theorem continuation_transpose {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S) {τ : ℝ} {X : Matrix n n ℂ}
    (h : IsUnit (1 - (τ : ℂ) • (X * cplx S))) : continuation S τ Xᵀ = (continuation S τ X)ᵀ := by
  have h' := isUnit_one_sub_transpose hS h
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hd' := (Matrix.isUnit_iff_isUnit_det _).1 h'
  have e2 : (1 - (τ : ℂ) • (X * cplx S))ᵀ = 1 - (τ : ℂ) • (cplx S * Xᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hS]
  have hdt : IsUnit (1 - (τ : ℂ) • (cplx S * Xᵀ)).det := by
    rw [← e2, Matrix.det_transpose]
    exact hd
  have push : (1 - (τ : ℂ) • (Xᵀ * cplx S)) * Xᵀ = Xᵀ * (1 - (τ : ℂ) • (cplx S * Xᵀ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  rw [continuation, continuation, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, e2]
  calc (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹ * Xᵀ
      = (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹ * Xᵀ * ((1 - (τ : ℂ) • (cplx S * Xᵀ)) *
          (1 - (τ : ℂ) • (cplx S * Xᵀ))⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdt, Matrix.mul_one]
    _ = (1 - (τ : ℂ) • (Xᵀ * cplx S))⁻¹ * ((1 - (τ : ℂ) • (Xᵀ * cplx S)) * Xᵀ) *
          (1 - (τ : ℂ) • (cplx S * Xᵀ))⁻¹ := by rw [push]; simp only [Matrix.mul_assoc]
    _ = Xᵀ * (1 - (τ : ℂ) • (cplx S * Xᵀ))⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd', Matrix.one_mul]

omit [Fintype n] [DecidableEq n] in
/-- `h^{-2} = τ + η` for `h = (τ + η)^{-1/2}`, `τ + η ≥ 0`. -/
lemma heightLength_rpow_neg_two {τ η : ℝ} (h : 0 ≤ τ + η) : heightLength τ η ^ (-2 : ℝ) = τ + η := by
  rw [heightLength, ← Real.rpow_mul h]
  norm_num

/-- `‖1‖ ≤ 1` for the operator norm (also when `n` is empty). -/
lemma matOpNorm_one_le : matOpNorm (1 : Matrix n n ℂ) ≤ 1 := by
  unfold matOpNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

end QD.Lib.ContinuationReverse
