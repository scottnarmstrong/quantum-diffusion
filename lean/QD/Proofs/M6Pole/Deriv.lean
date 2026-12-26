module

public import QD.Proofs.M6Pole.Level
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Lemma 10.10, Step 1: the first two derivatives of the level

Along the line `Q + yV`, `X_y = F(Q + yV) - dilation(Q + yV)` has `Tr X_y⁻² = 2M (C_op/16)⁻²` for every `y` ((10.9)), so the
variations of `QD.M6Pole.Line` apply. In the eigenbasis of `dilation Q` (weights `r_j = wt F Q j`):

* `level_first`: `DF(Q)V · ∑ r_j³ = ∑ r_j³ Re (L̂)_jj`, `L = dilation V`;
* `level_second`: `D²F(Q)[V,V] · ∑ r_j³ = ∑_{j,k} (2 r_j³ r_k + r_j² r_k²) |Â_jk|²`, `A = DF(Q)V - L`.
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- `X_y = F(Q + yV) - dilation(Q + yV)`. -/
noncomputable def curve (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) :
    Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  (F (Q + y • V) : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation (Q + y • V)

/-- Its derivative `DF(Q + yV)V - dilation V`. -/
noncomputable def curveD (F : Matrix (Fin M) (Fin M) ℂ → ℝ) (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) :
    Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ :=
  (fderiv ℝ F (Q + y • V) V : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation V

lemma hasDerivAt_line (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) : HasDerivAt (fun t : ℝ => Q + t • V) V y := by
  simpa using ((hasDerivAt_id y).smul_const V).const_add Q

lemma hasDerivAt_curve (hFd : Differentiable ℝ F) (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) :
    HasDerivAt (curve F Q V) (curveD F Q V y) y := by
  have h1 : HasDerivAt (fun t => F (Q + t • V)) (fderiv ℝ F (Q + y • V) V) y :=
    HasFDerivAt.comp_hasDerivAt y (hFd (Q + y • V)).hasFDerivAt (hasDerivAt_line Q V y)
  have h2 := (h1.ofReal_comp.smul_const (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)).sub
    (((hasDerivAt_id y).smul_const (dilation V)).const_add (dilation Q))
  have e : curve F Q V = fun t => (F (Q + t • V) : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) -
      (dilation Q + id t • dilation V) := by
    funext t
    rw [curve, dilation_add_smul, id]
  rw [e]
  convert h2 using 1
  rw [curveD, one_smul]

lemma hasDerivAt_curveD (hFs : ContDiff ℝ 2 F) (Q V : Matrix (Fin M) (Fin M) ℂ) :
    HasDerivAt (curveD F Q V) ((fderiv ℝ (fderiv ℝ F) Q V V : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ))
      0 := by
  have hdd : Differentiable ℝ (fderiv ℝ F) := (hFs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg : HasFDerivAt (fun B => fderiv ℝ F B V)
      ((fderiv ℝ (fderiv ℝ F) Q).flip V) (Q + (0 : ℝ) • V) := by
    rw [zero_smul, add_zero]
    have := (hdd Q).hasFDerivAt.clm_apply (hasFDerivAt_const V Q)
    simpa using this
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg (hasDerivAt_line Q V 0)
  simp only [ContinuousLinearMap.flip_apply] at h2
  have h3 := (h2.ofReal_comp.smul_const (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)).sub_const (dilation V)
  exact h3

variable (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B))
include hF

lemma curve_isUnit (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) : IsUnit (curve F Q V y) :=
  (inv_level hF (Q + y • V)).2

include hM in
lemma curve_trace (Q V : Matrix (Fin M) (Fin M) ℂ) (y : ℝ) :
    ((curve F Q V y)⁻¹ * (curve F Q V y)⁻¹).trace = 2 * M * ((((Cop / 16) ^ 2)⁻¹ : ℝ) : ℂ) :=
  trace_level hM hF (Q + y • V)

omit hF in
lemma curve_zero (Q V : Matrix (Fin M) (Fin M) ℂ) :
    curve F Q V 0 = (F Q : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation Q := by
  simp [curve]

omit hF in
lemma curveD_zero (Q V : Matrix (Fin M) (Fin M) ℂ) :
    curveD F Q V 0 = (fderiv ℝ F Q V : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation V := by
  simp [curveD]

omit hF in
lemma hat_smul_one_sub (U : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) (hU : Uᴴ * U = 1) (c : ℂ)
    (L : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) : hat U (c • 1 - L) = c • 1 - hat U L := by
  unfold hat
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]

omit hF in
lemma cdg_cube (U : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) (hU : Uᴴ * U = 1) (a : Fin M ⊕ Fin M → ℝ) :
    cdg U a * cdg U a * cdg U a = cdg U fun j => a j ^ 3 := by
  rw [cdg_mul hU, cdg_mul hU]
  congr 1
  funext j
  ring

include hM in
/-- **The first variation** `ξ' = ∑ r_j³ (L̂)_jj / ∑ r_j³`. -/
theorem level_first (hFd : Differentiable ℝ F) (Q V : Matrix (Fin M) (Fin M) ℂ) :
    fderiv ℝ F Q V * ∑ j, wt F Q j ^ 3 = ∑ j, wt F Q j ^ 3 * (hat (bU Q) (dilation V) j j).re := by
  have h := trace_cube_mul_eq_zero (hasDerivAt_curve hFd Q V) (curve_isUnit hF Q V) (curve_trace hM hF Q V) 0
  rw [curve_zero, curveD_zero, (inv_level hF Q).1, cdg_cube _ (evU_star_mul _), trace_cdg_mul,
    hat_smul_one_sub _ (evU_star_mul _)] at h
  have h' := congrArg Complex.re h
  simp only [Complex.re_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h'
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h']
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit hF in
lemma isHermitian_real_smul_one_sub (c : ℝ) {L : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ} (hL : L.IsHermitian) :
    ((c : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - L).IsHermitian := by
  refine Matrix.IsHermitian.sub ?_ hL
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

include hM in
/-- **The second variation** ((10.39), numerator): `D²F(Q)[V,V] ∑ r_j³ = ∑_{j,k} (2r_j³r_k + r_j²r_k²)|Â_jk|²`. -/
theorem level_second (hFs : ContDiff ℝ 2 F) (Q V : Matrix (Fin M) (Fin M) ℂ) :
    fderiv ℝ (fderiv ℝ F) Q V V * ∑ j, wt F Q j ^ 3 =
      ∑ j, ∑ k, (2 * wt F Q j ^ 3 * wt F Q k + wt F Q j ^ 2 * wt F Q k ^ 2) *
        ‖hat (bU Q) ((fderiv ℝ F Q V : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation V) j k‖ ^ 2 := by
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have h := trace_second_variation (hasDerivAt_curve hFd Q V) (hasDerivAt_curveD hFs Q V) (curve_isUnit hF Q V)
    (curve_trace hM hF Q V)
  have hU := evU_star_mul (dilation_isHermitian Q)
  have hA := isHermitian_real_smul_one_sub (fderiv ℝ F Q V) (dilation_isHermitian V)
  rw [curve_zero, curveD_zero, (inv_level hF Q).1] at h
  set U := bU Q
  set w := wt F Q
  set A := ((fderiv ℝ F Q V : ℝ) : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - dilation V
  rw [cdg_cube _ hU, show cdg U w * cdg U w * A * cdg U w * cdg U w * A =
      (cdg U w * cdg U w) * A * (cdg U w * cdg U w) * A by noncomm_ring, cdg_mul hU, trace_cdg_sandwich _ _ _ hA,
    trace_cdg_sandwich _ _ _ hA, trace_cdg_mul, show hat U ((fderiv ℝ (fderiv ℝ F) Q V V : ℂ) • 1) =
      (fderiv ℝ (fderiv ℝ F) Q V V : ℂ) • 1 by unfold hat; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]] at h
  have h' := congrArg Complex.re h
  simp only [Complex.re_sum, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Complex.ofReal_re, Complex.add_re, Complex.re_mul_ofReal] at h'
  have e3 : ((2 : ℂ) * ∑ j, ∑ k, ((w j ^ 3 * w k * ‖hat U A j k‖ ^ 2 : ℝ) : ℂ)).re =
      2 * ∑ j, ∑ k, w j ^ 3 * w k * ‖hat U A j k‖ ^ 2 := by
    rw [show ((2 : ℂ) * ∑ j, ∑ k, ((w j ^ 3 * w k * ‖hat U A j k‖ ^ 2 : ℝ) : ℂ)) =
      ((2 * ∑ j, ∑ k, w j ^ 3 * w k * ‖hat U A j k‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [e3] at h'
  rw [Finset.mul_sum]
  calc ∑ j, fderiv ℝ (fderiv ℝ F) Q V V * w j ^ 3 = ∑ j, w j ^ 3 * fderiv ℝ (fderiv ℝ F) Q V V :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = 2 * ∑ j, ∑ k, w j ^ 3 * w k * ‖hat U A j k‖ ^ 2 +
        ∑ j, ∑ k, w j * w j * (w k * w k) * ‖hat U A j k‖ ^ 2 := h'
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

end QD.M6Pole
