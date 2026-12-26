module

public import QD.Lib.SchattenNorm
public import QD.Lib.SchattenOne
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lemma 10.9: the bracket of the gradient by the nuclear norm

"By singular value decomposition and the triangle inequality in `ι`, the bracket of `Y` is therefore bounded by `4Y` times the
scalar variance bound": for a matrix `Γ` and a family `(B_ι)` whose bilinear tests `∑_ι |ψ^* B_ι ψ'|²` are at most `V` on unit
vectors, `∑_ι (Re Tr(Γ^* B_ι))² ≤ ‖Γ‖₁² V`.
-/

public section

open Matrix
open scoped Matrix

namespace QD.M6Moment

variable {m n κ : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype κ]

/-- The trace against `Γ` through the eigenvectors `v_k` of `Γ^* Γ`: `Tr(Γ^* B) = ∑_k (Γ v_k)^* (B v_k)`. -/
lemma trace_conjTranspose_mul_eq (Γ B : Matrix m n ℂ) :
    (Γᴴ * B).trace = ∑ k, star (fun i => (Γ * ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary :
      Matrix n n ℂ)) i k) ⬝ᵥ (B *ᵥ fun j => ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary :
        Matrix n n ℂ) j k) := by
  set U : Matrix n n ℂ := ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ)
  have hU : U * Uᴴ = 1 := QD.Lib.SchattenNorm.eigenvectorUnitary_mul_star_self _
  have e1 : (Γᴴ * B).trace = ((Γ * U)ᴴ * (B * U)).trace := by
    symm
    rw [conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [e1, trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [diag_apply, mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]

/-- The columns of the eigenvector unitary are unit vectors. -/
lemma sum_norm_sq_eigenvector (Γ : Matrix m n ℂ) (k : n) :
    ∑ j, ‖((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ) j k‖ ^ 2 = 1 := by
  set U : Matrix n n ℂ := ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := QD.Lib.SchattenNorm.eigenvectorUnitary_star_mul_self _
  have h := congrFun (congrFun hU k) k
  rw [mul_apply, one_apply_eq] at h
  have h2 : ((∑ j, ‖U j k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  exact_mod_cast h2

/-- The image `Γ v_k` has squared length the eigenvalue `λ_k` of `Γ^* Γ`. -/
lemma sum_norm_sq_image (Γ : Matrix m n ℂ) (k : n) :
    ∑ i, ‖(Γ * ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ)) i k‖ ^ 2 =
      QD.Lib.SchattenNorm.gram Γ k := by
  set U : Matrix n n ℂ := ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ)
  have h := congrFun (congrFun (QD.Lib.SchattenNorm.gram_diag Γ) k) k
  rw [mul_apply, diagonal_apply_eq] at h
  have h2 : ((∑ i, ‖(Γ * U) i k‖ ^ 2 : ℝ) : ℂ) = (QD.Lib.SchattenNorm.gram Γ k : ℂ) := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm]
    rfl
  exact_mod_cast h2

omit [DecidableEq n] in
/-- Minkowski's inequality in `ℓ²(κ)`: `(∑_ι (∑_k a_{kι})²)^{1/2} ≤ ∑_k (∑_ι a_{kι}²)^{1/2}`. -/
lemma sqrt_sum_sq_sum_le (a : n → κ → ℝ) :
    √(∑ ι, (∑ k, a k ι) ^ 2) ≤ ∑ k, √(∑ ι, a k ι ^ 2) := by
  have hnorm : ∀ v : EuclideanSpace ℝ κ, ‖v‖ = √(∑ ι, v ι ^ 2) := fun v => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have h := norm_sum_le (Finset.univ : Finset n) fun k => (WithLp.toLp 2 (a k) : EuclideanSpace ℝ κ)
  rw [hnorm] at h
  refine le_of_eq_of_le ?_ (h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => hnorm _)))
  congr 1
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp

/-- **The bracket of the gradient.** If the bilinear tests of `(B_ι)` on unit vectors are at most `V`, then
`∑_ι (Re Tr(Γ^* B_ι))² ≤ ‖Γ‖₁² V`. -/
theorem sum_sq_re_trace_le (Γ : Matrix m n ℂ) (B : κ → Matrix m n ℂ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ ψ : m → ℂ, ∀ ψ' : n → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ V) :
    ∑ ι, ((Γᴴ * B ι).trace.re) ^ 2 ≤ schattenNorm 1 Γ ^ 2 * V := by
  set U : Matrix n n ℂ := ((isHermitian_conjTranspose_mul_self Γ).eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set w : n → m → ℂ := fun k i => (Γ * U) i k
  set v : n → n → ℂ := fun k j => U j k
  set σ : n → ℝ := fun k => √(QD.Lib.SchattenNorm.gram Γ k)
  set a : n → κ → ℝ := fun k ι => ‖star (w k) ⬝ᵥ (B ι *ᵥ v k)‖
  -- each term is at most `σ_k` times a unit test
  have hterm : ∀ k, ∑ ι, a k ι ^ 2 ≤ σ k ^ 2 * V := by
    intro k
    have hw : ∑ i, ‖w k i‖ ^ 2 = σ k ^ 2 := by
      rw [Real.sq_sqrt (QD.Lib.SchattenNorm.gram_nonneg Γ k)]
      exact sum_norm_sq_image Γ k
    rcases (Real.sqrt_nonneg (QD.Lib.SchattenNorm.gram Γ k)).eq_or_lt with h0 | hpos
    · have hw0 : ∀ i, w k i = 0 := by
        intro i
        have h1 : ∑ i, ‖w k i‖ ^ 2 = 0 := by
          rw [hw]
          simp only [σ, ← h0]
          norm_num
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w k i‖)).1 h1 i (Finset.mem_univ _)
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      have hw0' : w k = 0 := funext hw0
      have : ∀ ι, a k ι = 0 := fun ι => by
        change ‖star (w k) ⬝ᵥ (B ι *ᵥ v k)‖ = 0
        rw [hw0', star_zero, zero_dotProduct, norm_zero]
      simp only [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact mul_nonneg (sq_nonneg _) hV0
    · set ψ : m → ℂ := fun i => ((σ k)⁻¹ : ℂ) * w k i
      have hψ : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
        simp only [ψ, norm_mul, mul_pow, ← Finset.mul_sum, hw, norm_inv, Complex.norm_real, Real.norm_eq_abs,
]
        rw [inv_pow, sq_abs]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')
      have hv : ∑ i, ‖v k i‖ ^ 2 = 1 := sum_norm_sq_eigenvector Γ k
      have h1 := hV ψ (v k) hψ hv
      have h2 : ∀ ι, a k ι = σ k * ‖star ψ ⬝ᵥ (B ι *ᵥ v k)‖ := by
        intro ι
        have e : star ψ = ((σ k)⁻¹ : ℂ) • star (w k) := by
          ext i
          simp [ψ]
        rw [e, smul_dotProduct, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      simp only [h2, mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  -- each trace is bounded by the sum of the tests
  have htr : ∀ ι, ((Γᴴ * B ι).trace.re) ^ 2 ≤ (∑ k, a k ι) ^ 2 := by
    intro ι
    have e := trace_conjTranspose_mul_eq Γ (B ι)
    have h1 : |(Γᴴ * B ι).trace.re| ≤ ∑ k, a k ι := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [e]
      exact norm_sum_le _ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum : ∑ ι, ((Γᴴ * B ι).trace.re) ^ 2 ≤ ∑ ι, (∑ k, a k ι) ^ 2 := Finset.sum_le_sum fun ι _ => htr ι
  have hmink := sqrt_sum_sq_sum_le a
  have hk : ∀ k, √(∑ ι, a k ι ^ 2) ≤ σ k * √V := by
    intro k
    change √(∑ ι, a k ι ^ 2) ≤ √(QD.Lib.SchattenNorm.gram Γ k) * √V
    rw [← Real.sqrt_sq (Real.sqrt_nonneg (QD.Lib.SchattenNorm.gram Γ k)), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hterm k)
  have hbound : √(∑ ι, (∑ k, a k ι) ^ 2) ≤ schattenNorm 1 Γ * √V := by
    refine hmink.trans ((Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, QD.Lib.SchattenOne.schattenNorm_one_eq]
  have hnn : 0 ≤ schattenNorm 1 Γ * √V :=
    mul_nonneg (QD.Lib.SchattenNorm.schattenNorm_nonneg 1 Γ) (Real.sqrt_nonneg V)
  have hfin : ∑ ι, (∑ k, a k ι) ^ 2 ≤ (schattenNorm 1 Γ * √V) ^ 2 := by
    have h0 : 0 ≤ ∑ ι, (∑ k, a k ι) ^ 2 := Finset.sum_nonneg fun ι _ => sq_nonneg _
    calc ∑ ι, (∑ k, a k ι) ^ 2 = √(∑ ι, (∑ k, a k ι) ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (schattenNorm 1 Γ * √V) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
  refine hsum.trans (hfin.trans (le_of_eq ?_))
  rw [mul_pow, Real.sq_sqrt hV0]

end QD.M6Moment
