module

public import QD.Defs.Observables.Laws
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 17.1, Step 5: the size of `a_J` in the range (§17.2)

The polynomial of Proposition 16.2 involves `‖a‖ + ‖a^{-1}‖`; on the range (17.13) `(c_*/4) Id ⪯ a ⪯ ½ Id` it is
bounded: `matOpNorm_le_of_loewner` (`‖a‖ ≤ hi`, by the Rayleigh quotient of a symmetric matrix) and `matOpNorm_inv_le_of_loewner`
(`‖a^{-1}‖ ≤ lo^{-1}`, coercivity).
-/

@[expose] public section

open Matrix

namespace QD.PResponse

/-- The quadratic form as an inner product on Euclidean space. -/
lemma inner_toEuclideanCLM_self (A : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) y = dotProduct y.ofLp (A *ᵥ y.ofLp) := by
  conv_lhs => rw [show y = WithLp.toLp 2 y.ofLp from rfl]
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, star_trivial]

lemma dotProduct_self_eq_norm_sq (y : EuclideanSpace ℝ (Fin 3)) : dotProduct y.ofLp y.ofLp = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [show y = WithLp.toLp 2 y.ofLp from rfl]
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- **`‖a‖ ≤ hi`** for a symmetric `a` with `lo Id ⪯ a ⪯ hi Id`, `0 ≤ lo`. -/
lemma matOpNorm_le_of_loewner {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hhi : 0 ≤ hi) (hL : IsLoewnerBetween lo hi A) : matOpNorm A ≤ hi := by
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  have hsym : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 hH
  unfold matOpNorm
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsym]
  refine ciSup_le fun y => ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
    inner_toEuclideanCLM_self]
  have h := hL y.ofLp
  rw [dotProduct_self_eq_norm_sq] at h
  rcases eq_or_lt_of_le (sq_nonneg ‖y‖) with h0 | h0
  · rw [← h0, div_zero, abs_zero]
    exact hhi
  · rw [abs_le, le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> nlinarith [h.1, h.2]

/-- **`‖a^{-1}‖ ≤ lo^{-1}`** for an invertible `a ⪰ lo Id`, `lo > 0`. -/
lemma matOpNorm_inv_le_of_loewner {A : Matrix (Fin 3) (Fin 3) ℝ} (hdet : IsUnit A.det) {lo hi : ℝ} (hlo : 0 < lo)
    (hL : IsLoewnerBetween lo hi A) : matOpNorm A⁻¹ ≤ lo⁻¹ := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hlo.le) fun x => ?_
  set y := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x
  have hx : Matrix.toEuclideanCLM (𝕜 := ℝ) A y = x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) x = x
    rw [← map_mul, Matrix.mul_nonsing_inv A hdet, map_one, one_apply_eq_self]
  have h1 : lo * ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    have h := (hL y.ofLp).1
    rw [dotProduct_self_eq_norm_sq, ← inner_toEuclideanCLM_self, hx] at h
    exact h.trans (real_inner_le_norm x y)
  rw [le_inv_mul_iff₀ hlo]
  rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg x
  · nlinarith

end QD.PResponse
