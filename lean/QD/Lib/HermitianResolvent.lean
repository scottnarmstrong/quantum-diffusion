module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Library: the resolvent of a Hermitian matrix off the real axis

For Hermitian `H` and `Im z ≠ 0`, on either side of the axis: `|Im z| ‖v‖ ≤ ‖(H - z) v‖`, so `H - z` is invertible with
`‖(H - z)⁻¹‖ ≤ |Im z|⁻¹`, and every entry of the resolvent has the complex derivative given by the entry of its square
(`∂_z G = G²`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace QD.Lib.HermitianResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ}

/-- The lower bound of `H - z` on vectors: the imaginary part of `⟨v, (H - z) v⟩` is `-Im z ‖v‖²`. -/
lemma abs_im_mul_norm_le (hH : H.IsHermitian) (z : ℂ) (v : EuclideanSpace ℂ ι) :
    |z.im| * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ)) v‖ := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) H with hT
  have hsa : IsSelfAdjoint T := hH.isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ))
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ)) v = T v - z • v := by
    rw [map_sub, map_smul, map_one]
    rfl
  have hre : (⟪v, T v⟫_ℂ).im = 0 := hsa.isSymmetric.im_inner_self_apply v
  have him : (⟪v, T v - z • v⟫_ℂ).im = -(z.im * ‖v‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hre]
    simp [← Complex.ofReal_pow]
  have h : |z.im| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖T v - z • v‖ := by
    have h1 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v (T v - z • v))
    rwa [him, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)] at h1
  rw [e]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h0
    calc ‖v‖ * (|z.im| * ‖v‖) = |z.im| * ‖v‖ ^ 2 := by ring
      _ ≤ _ := h

/-- `H - z` is invertible off the real axis. -/
lemma isUnit_sub_smul_one (hH : H.IsHermitian) (hz : z.im ≠ 0) : IsUnit (H - z • (1 : Matrix ι ι ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h := abs_im_mul_norm_le hH z (WithLp.toLp 2 (a - b))
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ)) (WithLp.toLp 2 (a - b)) = 0 := by
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_sub, hab, sub_self, WithLp.toLp_zero]
  rw [h0, norm_zero] at h
  have h1 : ‖WithLp.toLp 2 (a - b)‖ ≤ 0 :=
    le_of_mul_le_mul_left (h.trans_eq (mul_zero _).symm) (abs_pos.2 hz)
  exact sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 (norm_le_zero_iff.1 h1))

/-- `‖(H - z)⁻¹‖ ≤ |Im z|⁻¹` off the real axis. -/
lemma norm_inv_sub_smul_one_le (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ‖(H - z • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
  have hpos : 0 < |z.im| := abs_pos.2 hz
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sub_smul_one hH hz)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hpos.le) fun u => ?_
  have h := abs_im_mul_norm_le hH z (Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ))⁻¹ u)
  have hback : Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (H - z • (1 : Matrix ι ι ℂ))⁻¹ u) = u := by
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one,
      one_apply_eq_self]
  rw [hback] at h
  rwa [inv_mul_eq_div, le_div_iff₀' hpos]

/-- `∂_z G = G²`, entry by entry, for the resolvent `G(z) = (H - z)⁻¹` of a Hermitian matrix. -/
lemma hasDerivAt_inv_sub_smul_one_apply (hH : H.IsHermitian) (hz : z.im ≠ 0) (p q : ι) :
    HasDerivAt (fun w : ℂ => (H - w • (1 : Matrix ι ι ℂ))⁻¹ p q)
      (((H - z • (1 : Matrix ι ι ℂ))⁻¹ * (H - z • (1 : Matrix ι ι ℂ))⁻¹) p q) z := by
  obtain ⟨u, hu⟩ := isUnit_sub_smul_one hH hz
  have hline : HasDerivAt (fun w : ℂ => H - w • (1 : Matrix ι ι ℂ)) (-1) z := by
    have h0 : HasDerivAt (fun w : ℂ => w • (1 : Matrix ι ι ℂ)) ((1 : ℂ) • (1 : Matrix ι ι ℂ)) z :=
      HasDerivAt.smul_const (hasDerivAt_id z) 1
    rw [one_smul] at h0
    exact HasDerivAt.const_sub H h0
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq z hline hu
  have h := (Matrix.entryLinearMap ℂ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z hinv
  have hval : (↑u⁻¹ : Matrix ι ι ℂ) = (H - z • (1 : Matrix ι ι ℂ))⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  simp only [Matrix.nonsing_inv_eq_ringInverse] at hval ⊢
  simpa [Function.comp_def, hval] using h

end QD.Lib.HermitianResolvent
