module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the operator norm from the bilinear forms at unit vectors

`matOpNorm Z ≤ B` when `|u^* Z u'| ≤ B` for all unit vectors `u, u'` of `ℂ^M`.
-/

public section

open Matrix

namespace QD.Lib.OpNormBilin

variable {M : ℕ}

/-- The operator norm is at most the largest `|u^* Z u'|` over unit vectors. -/
lemma matOpNorm_le_of_bilin (Z : Matrix (Fin M) (Fin M) ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u u' : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖u'‖ = 1 → ‖star u.ofLp ⬝ᵥ (Z *ᵥ u'.ofLp)‖ ≤ B) :
    matOpNorm Z ≤ B := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  set y := toEuclideanCLM (𝕜 := ℂ) Z v with hy
  by_cases hv : v = 0
  · simp [hy, hv]
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]
    positivity
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  have hu : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hny]
  have hu' : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnv]
  have key := h _ _ hu hu'
  have hyv : Z *ᵥ v.ofLp = y.ofLp := by rw [hy, ofLp_toEuclideanCLM]
  have hyy : star y.ofLp ⬝ᵥ y.ofLp = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul, hyv, star_smul, smul_dotProduct, dotProduct_smul, hyy] at key
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_norm, abs_pow] at key
  have e : ‖y‖⁻¹ * (‖v‖⁻¹ * ‖y‖ ^ 2) = ‖y‖ / ‖v‖ := by
    field_simp
  rw [e, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnv))] at key
  exact key

end QD.Lib.OpNormBilin
