module

public import QD.Lib.ContinuationInverses
public import QD.Lib.PropagationShared
public import QD.Lib.DistOppLimit

/-!
# Proposition 11.1: the relative error passes to limits

Source: (the common stop includes the relative error at a real parameter; "(11.8)
also keeps the inverse in (11.3) bounded"). The relative error `ε(τ) = ‖𝒞_τ - 𝒰_τ‖_{𝒰_τ}` is the relative norm of
matrices depending continuously on `(τ, T, X)` wherever `T`, `1 + τX(1 - S)` and `𝒦 + τ` are invertible. Near the reference
(`‖T - 1‖ ≤ 1/8`), `𝒦 + τ = T^{-t}(1 - S + τTᵗT)T^{-1}` is invertible, and the relative norm is lower semicontinuous, so a bound
on the relative error passes to limits.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Propagation

open QD.Lib.DistOppLimit

open QD.Lib.BranchRegularity

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

lemma norm_one_le : ‖(1 : Matrix σ σ ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le

lemma norm_cplx_le_one {S : Matrix σ σ ℝ} {B : Matrix σ σ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) :
    ‖cplx S‖ ≤ 1 := by
  rw [hSB, norm_smul, norm_inv, Complex.norm_ofNat]
  have := (norm_add_le (1 : Matrix σ σ ℂ) B).trans (add_le_add norm_one_le hB)
  linarith

/-- `T_τ - 1 = v_*⁻¹ diag(v - v_*) 𝒬` at a real parameter (`Δ = 0`). -/
lemma transformT_sub_one (𝒬 : Matrix σ σ ℂ) {τ : ℝ} (hτ : τ ≠ 0) {vS : ℂ} (hv : vS ≠ 0) (v : σ → ℂ) :
    transformT 𝒬 τ 0 vS v - 1 = vS⁻¹ • (Matrix.diagonal (fun x => v x - vS) * 𝒬) := by
  unfold transformT
  have e : (τ : ℂ) / (0 + τ * vS) = vS⁻¹ := by
    have : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
    rw [zero_add]
    field_simp
  rw [e, add_sub_cancel_left]

/-- **`𝒦 + τ` is invertible near the reference**: `𝒦 + τ = T^{-t}(1 - S + τTᵗT)T^{-1}` with `‖TᵗT - 1‖ < 1/2`. -/
lemma isUnit_refK_add {S : Matrix σ σ ℝ} (hS : ‖cplx S‖ ≤ 1) {T : Matrix σ σ ℂ} (hT : ‖T - 1‖ ≤ 1 / 8) {τ : ℝ}
    (hτ : 0 < τ) : IsUnit (refK S T + (τ : ℂ) • 1) := by
  have hTu : IsUnit T := QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hT (by norm_num)
  have hTn : ‖T‖ ≤ 9 / 8 := by
    have := norm_add_le (T - 1) 1
    rw [sub_add_cancel] at this
    linarith [norm_one_le (σ := σ)]
  have hTT : ‖Tᵀ * T - 1‖ ≤ 1 / 2 := by
    have e : Tᵀ * T - 1 = Tᵀ * (T - 1) + (T - 1)ᵀ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_one]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_mul_le Tᵀ (T - 1)).trans (mul_le_mul ((QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hTn) hT
      (norm_nonneg _) (by norm_num))
    have h2 := (QD.Lib.MatrixBasics.norm_transpose_le_self (T - 1)).trans hT
    linarith
  -- `A = 1 - S + τTᵗT` is invertible
  have hA : IsUnit (1 - cplx S + (τ : ℂ) • (Tᵀ * T)) := by
    have hq : ‖cplx S - (τ : ℂ) • (Tᵀ * T - 1)‖ ≤ 1 + τ / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      nlinarith
    have h := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hq
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)).1
    have e : ((1 + τ : ℝ) : ℂ) • (1 : Matrix σ σ ℂ) - (cplx S - (τ : ℂ) • (Tᵀ * T - 1)) =
        1 - cplx S + (τ : ℂ) • (Tᵀ * T) := by
      push_cast
      rw [smul_sub, add_smul, one_smul]
      abel
    rwa [e] at h
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hTu
  have hTi : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hTi' : (T⁻¹)ᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTi, Matrix.transpose_one]
  have e : refK S T + (τ : ℂ) • 1 = (T⁻¹)ᵀ * (1 - cplx S + (τ : ℂ) • (Tᵀ * T)) * T⁻¹ := by
    unfold refK
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc (T⁻¹)ᵀ, hTi',
      Matrix.one_mul, hTi]
  rw [e]
  have hu1 : IsUnit (T⁻¹)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.isUnit_nonsing_inv_iff).2 hTu
  exact (hu1.mul hA).mul ((Matrix.isUnit_nonsing_inv_iff).2 hTu)

/-- The reference form `𝒰_τ = Tᵗ 𝒦(𝒦 + τ)⁻¹ T` is continuous where `T` and `𝒦 + τ` are invertible. -/
lemma tendsto_refU (S : Matrix σ σ ℝ) {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ))
    {Tk : α → Matrix σ σ ℂ} {T : Matrix σ σ ℂ} (hT : Tendsto Tk l (𝓝 T)) (hTu : IsUnit T)
    (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) : Tendsto (fun k => refU S (τk k) (Tk k)) l (𝓝 (refU S τ T)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hTi := tendsto_inv_of_isUnit hT hTu
  have hK : Tendsto (fun k => refK S (Tk k)) l (𝓝 (refK S T)) := by
    unfold refK
    exact (((continuous_id.matrix_transpose.tendsto _).comp hTi).mul_const _).mul hTi
  have hKi := tendsto_inv_of_isUnit (hK.add (hτc.smul_const 1)) hKu
  unfold refU refF
  exact ((continuous_id.matrix_transpose.tendsto _).comp hT |>.mul (hK.mul hKi)).mul hT

/-- The transfer `𝓕_τ = 1 - (1 + τX(1 - S))⁻¹ τX` is continuous where `1 + τX(1 - S)` is invertible. -/
lemma tendsto_transfer (S : Matrix σ σ ℝ) {α : Type*} {l : Filter α} {τk : α → ℝ} {τ : ℝ} (hτ : Tendsto τk l (𝓝 τ))
    {Xk : α → Matrix σ σ ℂ} {X : Matrix σ σ ℂ} (hX : Tendsto Xk l (𝓝 X))
    (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    Tendsto (fun k => transfer S (τk k) (Xk k)) l (𝓝 (transfer S τ X)) := by
  have hτc : Tendsto (fun k => ((τk k : ℝ) : ℂ)) l (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hτ
  have hA := tendsto_inv_of_isUnit (tendsto_const_nhds.add (hτc.smul (hX.mul_const (1 - cplx S)))) hu
  unfold transfer
  exact tendsto_const_nhds.sub (hA.mul (hτc.smul hX))

/-- **The relative error passes to limits** where `T`, `1 + τX(1 - S)` and `𝒦 + τ` are invertible. -/
theorem relError_le_of_tendsto (S : Matrix σ σ ℝ) {τk : ℕ → ℝ} {τ : ℝ} (hτ : Tendsto τk atTop (𝓝 τ))
    {Tk Xk : ℕ → Matrix σ σ ℂ} {T X : Matrix σ σ ℂ} (hT : Tendsto Tk atTop (𝓝 T)) (hX : Tendsto Xk atTop (𝓝 X))
    (hTu : IsUnit T) (hKu : IsUnit (refK S T + (τ : ℂ) • 1)) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    {C : ℝ≥0∞} (h : ∀ k, relError S (τk k) (Tk k) (Xk k) ≤ C) : relError S τ T X ≤ C := by
  have hU := tendsto_refU S hτ hT hTu hKu
  have hC : Tendsto (fun k => comparisonC (Tk k) (transfer S (τk k) (Xk k))) atTop
      (𝓝 (comparisonC T (transfer S τ X))) := by
    unfold comparisonC
    exact (((continuous_id.matrix_transpose.tendsto _).comp hT).mul (tendsto_transfer S hτ hX hu)).mul hT
  exact relNorm_le_of_tendsto hU (hC.sub hU) (Eventually.of_forall h)

end QD.Propagation
