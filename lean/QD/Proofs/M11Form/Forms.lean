module

public import QD.Lib.SmoothCompare
public import QD.Lib.RelNorm
public import QD.Lib.EnergyForm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Lib.PhiEnergy

/-!
# Lemma 16.5, Steps 1-3: the energy `ℰ_τ` and its relative norm

`0 ⪯ Id - ℰ_τ`, so a relative bound gives an operator bound; `ℰ_τ` is real and symmetric, so the relative norm is unchanged by
the transpose; `ℰ_τ` is an energy floor at `r = J` (the hypothesis of Lemma 5.16); and `‖Id - τℰ_τ‖ ≤ 1`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal

open QD.Lib.RelNormForms QD.Lib.Smooth

namespace QD.M11Form

open QD.Lib.PhiEnergy

variable {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ}

/-- `Id - ℰ_τ ⪰ 0`. -/
lemma posSemidef_one_sub_phi (hS : IsWalk S) (J : ℝ) : (1 - phi J S).PosSemidef := by
  have h1 : (1 - phi J S).IsHermitian := Matrix.isHermitian_one.sub (phi_posSemidef hS J).1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (h1.im_star_dotProduct_mulVec_self x).symm⟩
  have h2 := phi_form_le hS J x 0
  have h0 : dform S (0 : Λ → ℂ) = 0 := by simp [dform]
  rw [sub_zero, h0, mul_zero, add_zero] at h2
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  change 0 ≤ (star x ⬝ᵥ x - star x ⬝ᵥ (phi J S *ᵥ x)).re
  rw [Complex.sub_re, re_star_dot_self]
  linarith

/-- A relative bound for `ℰ_τ` gives an operator bound. -/
lemma norm_le_of_relNorm_phi (hS : IsWalk S) (J : ℝ) {Y : Matrix Λ Λ ℂ} {k : ℝ} (hk : 0 ≤ k)
    (h : relNorm (phi J S) Y ≤ ENNReal.ofReal k) : ‖Y‖ ≤ k := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun v => ?_
  have hsq : ∀ u : EuclideanSpace ℂ Λ, √(sq u.ofLp) = ‖u‖ := fun u => by
    rw [EuclideanSpace.norm_eq]
    rfl
  set w := Matrix.toEuclideanCLM (𝕜 := ℂ) Y v with hw
  have hwo : w.ofLp = Y *ᵥ v.ofLp := by rw [hw, Matrix.ofLp_toEuclideanCLM]
  have h1 := norm_form_le_of_relNorm_le hk h w.ofLp v.ofLp
  rw [← hwo] at h1
  have h2 : ‖w‖ ^ 2 ≤ ‖star w.ofLp ⬝ᵥ w.ofLp‖ := by
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    rw [re_star_dot_self, ← hsq, Real.sq_sqrt (sq_nonneg' _)]
  have h3 : ‖w‖ * ‖w‖ ≤ (k * ‖v‖) * ‖w‖ := by
    rw [← _root_.sq]
    refine h2.trans (h1.trans ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ((formLen_phi_le hS J _).trans_eq (hsq w)) hk)
      ((formLen_phi_le hS J _).trans_eq (hsq v)) (formLen_nonneg _ _) (mul_nonneg hk (norm_nonneg _))).trans_eq ?_
    ring
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hk (norm_nonneg _)
  · exact le_of_mul_le_mul_right h3 h0

/-- The relative norm for `ℰ_τ` is unchanged by the transpose. -/
lemma relNorm_phi_transpose_le (hS : IsWalk S) (J : ℝ) {Y : Matrix Λ Λ ℂ} {k : ℝ} (hk : 0 ≤ k)
    (h : relNorm (phi J S) Y ≤ ENNReal.ofReal k) : relNorm (phi J S) Yᵀ ≤ ENNReal.ofReal k := by
  refine relNorm_le_of_norm_form_le hk fun f w => ?_
  have e : star f ⬝ᵥ (Yᵀ *ᵥ w) = star (star w) ⬝ᵥ (Y *ᵥ star f) := by
    rw [star_star, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [e]
  refine (norm_form_le_of_relNorm_le hk h _ _).trans_eq ?_
  rw [formLen_phi_star hS, formLen_phi_star hS]
  ring

/-- `‖Id - τℰ_τ‖ ≤ 1` for `0 ≤ τ ≤ 1`. -/
lemma norm_one_sub_smul_phi_le (hS : IsWalk S) (J : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖1 - (τ : ℂ) • phi J S‖ ≤ 1 := by
  have e : 1 - (τ : ℂ) • phi J S = ((1 - τ : ℝ) : ℂ) • 1 + (τ : ℂ) • smo J S := by
    rw [phi, Complex.ofReal_sub, Complex.ofReal_one]
    module
  have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖smo J S‖ ≤ 1 := norm_smo_le hS J
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg hτ0]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hτ0)).trans_eq ?_
  ring

end QD.M11Form
