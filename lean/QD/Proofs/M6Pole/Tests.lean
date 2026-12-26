module

public import QD.Proofs.M6Pole.Blocks
public import QD.Proofs.M6Pole.Eigen

/-!
# Lemma 10.10, Step 2: the bilinear tests of the dilation in the eigenbasis (proof of Lemma 10.10)

"`∑_ι |ψ^* L_ι ψ'|² ≤ v₂/M` for every two unit vectors": from the scalar bound of Lemma 10.8 for the blocks (unit vectors
of `ℂ^M`), the tests of the dilations are sums of two block tests, so `∑_ι |f^* 𝒟(B_ι) g|² ≤ 2S ‖f‖²‖g‖²`; the entries of
`U^* 𝒟(B_ι) U` are such tests with the unit columns of `U`.
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {m : Type*} [Fintype m] [DecidableEq m] {κ : Type*} [Fintype κ]

/-- The `j`-th column. -/
def col {n : Type*} (U : Matrix n n ℂ) (j : n) : n → ℂ := fun i => U i j

omit [DecidableEq m] in
lemma hat_apply (U X : Matrix m m ℂ) (j k : m) : hat U X j k = star (col U j) ⬝ᵥ (X *ᵥ col U k) := by
  simp only [hat, Matrix.mul_apply, dotProduct, mulVec, col, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

lemma nv_col {U : Matrix m m ℂ} (hU : Uᴴ * U = 1) (j : m) : nv (col U j) = 1 := by
  have h : ((nv (col U j) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [nv_sq_eq]
    have e := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    rw [← e]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, col, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h' : nv (col U j) ^ 2 = 1 := by exact_mod_cast h
  have h0 := nv_nonneg (col U j)
  nlinarith [h']

omit [DecidableEq m] in
lemma dot_smul_smul (B : Matrix m m ℂ) (a b : ℝ) (φ φ' : m → ℂ) :
    star ((a : ℂ) • φ) ⬝ᵥ (B *ᵥ ((b : ℂ) • φ')) = ((a * b : ℝ) : ℂ) * (star φ ⬝ᵥ (B *ᵥ φ')) := by
  rw [Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq m] in
lemma nv_smul_inv {φ : m → ℂ} (h : nv φ ≠ 0) : ∑ i, ‖(((nv φ)⁻¹ : ℝ) : ℂ) • φ i‖ ^ 2 = 1 := by
  have e : ∑ i, ‖(((nv φ)⁻¹ : ℝ) : ℂ) • φ i‖ ^ 2 = (nv φ)⁻¹ ^ 2 * nv φ ^ 2 := by
    rw [nv_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (nv_nonneg φ))]
    ring
  rw [e, ← mul_pow, inv_mul_cancel₀ h, one_pow]

omit [DecidableEq m] in
/-- The tests for unit vectors give the tests for all vectors. -/
lemma tests_homog (B : κ → Matrix m m ℂ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ ψ ψ' : m → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 → ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S)
    (φ φ' : m → ℂ) : ∑ ι, ‖star φ ⬝ᵥ (B ι *ᵥ φ')‖ ^ 2 ≤ S * nv φ ^ 2 * nv φ' ^ 2 := by
  by_cases h0 : nv φ = 0
  · have : φ = 0 := by
      have h1 : WithLp.toLp 2 φ = 0 := norm_eq_zero.1 h0
      exact congrArg WithLp.ofLp h1
    subst this
    simp only [star_zero, zero_dotProduct, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  by_cases h0' : nv φ' = 0
  · have : φ' = 0 := by
      have h1 : WithLp.toLp 2 φ' = 0 := norm_eq_zero.1 h0'
      exact congrArg WithLp.ofLp h1
    subst this
    simp only [Matrix.mulVec_zero, dotProduct_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  have hu := h _ _ (nv_smul_inv h0) (nv_smul_inv h0')
  simp only [← Pi.smul_def, dot_smul_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum] at hu
  have hp : 0 < (nv φ * nv φ') ^ 2 := by
    have := lt_of_le_of_ne (nv_nonneg φ) (Ne.symm h0)
    have := lt_of_le_of_ne (nv_nonneg φ') (Ne.symm h0')
    positivity
  have e : ∑ ι, ‖star φ ⬝ᵥ (B ι *ᵥ φ')‖ ^ 2 =
      (nv φ * nv φ') ^ 2 * ((nv φ)⁻¹ ^ 2 * (nv φ')⁻¹ ^ 2 * ∑ ι, ‖star φ ⬝ᵥ (B ι *ᵥ φ')‖ ^ 2) := by
    field_simp
  rw [e, show S * nv φ ^ 2 * nv φ' ^ 2 = (nv φ * nv φ') ^ 2 * S by ring]
  exact mul_le_mul_of_nonneg_left hu hp.le

omit [DecidableEq m] in
lemma star_dot_conjTranspose (B : Matrix m m ℂ) (f g : m → ℂ) :
    star f ⬝ᵥ (Bᴴ *ᵥ g) = star (star g ⬝ᵥ (B *ᵥ f)) := by
  simp only [dotProduct, mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

omit [DecidableEq m] in
/-- The tests of the dilations: `∑_ι |f^* 𝒟(B_ι) g|² ≤ 2S ‖f‖²‖g‖²`. -/
lemma dilation_tests (B : κ → Matrix m m ℂ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ φ φ' : m → ℂ, ∑ ι, ‖star φ ⬝ᵥ (B ι *ᵥ φ')‖ ^ 2 ≤ S * nv φ ^ 2 * nv φ' ^ 2) (f g : m ⊕ m → ℂ) :
    ∑ ι, ‖star f ⬝ᵥ (dilation (B ι) *ᵥ g)‖ ^ 2 ≤ 2 * S * nv f ^ 2 * nv g ^ 2 := by
  have h1 := h (fst f) (snd g)
  have h2 := h (fst g) (snd f)
  have hpt : ∀ ι, ‖star f ⬝ᵥ (dilation (B ι) *ᵥ g)‖ ^ 2 ≤
      2 * ‖star (fst f) ⬝ᵥ (B ι *ᵥ snd g)‖ ^ 2 + 2 * ‖star (fst g) ⬝ᵥ (B ι *ᵥ snd f)‖ ^ 2 := by
    intro ι
    rw [dot_dilation, star_dot_conjTranspose]
    have := norm_add_le (star (fst f) ⬝ᵥ (B ι *ᵥ snd g)) (star (star (fst g) ⬝ᵥ (B ι *ᵥ snd f)))
    rw [norm_star] at this
    nlinarith [norm_nonneg (star (fst f) ⬝ᵥ (B ι *ᵥ snd g)), norm_nonneg (star (fst g) ⬝ᵥ (B ι *ᵥ snd f)),
      norm_nonneg (star (fst f) ⬝ᵥ (B ι *ᵥ snd g) + star (star (fst g) ⬝ᵥ (B ι *ᵥ snd f))),
      sq_nonneg (‖star (fst f) ⬝ᵥ (B ι *ᵥ snd g)‖ - ‖star (fst g) ⬝ᵥ (B ι *ᵥ snd f)‖)]
  calc ∑ ι, ‖star f ⬝ᵥ (dilation (B ι) *ᵥ g)‖ ^ 2
      ≤ ∑ ι, (2 * ‖star (fst f) ⬝ᵥ (B ι *ᵥ snd g)‖ ^ 2 + 2 * ‖star (fst g) ⬝ᵥ (B ι *ᵥ snd f)‖ ^ 2) :=
        Finset.sum_le_sum fun ι _ => hpt ι
    _ = 2 * ∑ ι, ‖star (fst f) ⬝ᵥ (B ι *ᵥ snd g)‖ ^ 2 + 2 * ∑ ι, ‖star (fst g) ⬝ᵥ (B ι *ᵥ snd f)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (S * nv (fst f) ^ 2 * nv (snd g) ^ 2) + 2 * (S * nv (fst g) ^ 2 * nv (snd f) ^ 2) := by linarith
    _ ≤ 2 * S * nv f ^ 2 * nv g ^ 2 := by
        rw [nv_sq_split f, nv_sq_split g]
        have := mul_nonneg (sq_nonneg (nv (fst f))) (sq_nonneg (nv (fst g)))
        have := mul_nonneg (sq_nonneg (nv (snd f))) (sq_nonneg (nv (snd g)))
        nlinarith

/-- The entries of `U^* 𝒟(B_ι) U` for a unitary `U`. -/
lemma hat_dilation_tests (B : κ → Matrix m m ℂ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ φ φ' : m → ℂ, ∑ ι, ‖star φ ⬝ᵥ (B ι *ᵥ φ')‖ ^ 2 ≤ S * nv φ ^ 2 * nv φ' ^ 2)
    {U : Matrix (m ⊕ m) (m ⊕ m) ℂ} (hU : Uᴴ * U = 1) (j k : m ⊕ m) :
    ∑ ι, ‖hat U (dilation (B ι)) j k‖ ^ 2 ≤ 2 * S := by
  simp only [hat_apply]
  have h1 := dilation_tests B hS h (col U j) (col U k)
  rwa [nv_col hU, nv_col hU, one_pow, mul_one, mul_one] at h1

end QD.M6Pole
