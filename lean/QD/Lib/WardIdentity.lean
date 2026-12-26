module

public import QD.Defs.M4.Setting

/-!
# Library: the Ward identity for the shifted resolvent (§8)

`QD.Lib.ward_matrix` is the identity (8.18) (proof of Lemma 8.12) for an invertible matrix whose
anti-Hermitian part is a real site function. `QD.Lib.shiftedArg_ward` applies it to the matrix `H' - z - τ diag(S g)` on a branch
of Proposition 5.1, under the conclusions of the basic bounds (§8.1): invertibility, `A - A^* = -2i diag(D)` with
`D = Im z + τ S Im g`, and the lower bounds of `D`.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.Lib

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- **The Ward identity** (8.18) (proof of Lemma 8.12): if `A` is invertible and `A - A^* = -2i diag(d)` with `d` a real site
function, then `Im A⁻¹ = (A⁻¹)^* diag(d) A⁻¹ = A⁻¹ diag(d) (A⁻¹)^*`. -/
lemma ward_matrix (A : Matrix (σ × Fin M) (σ × Fin M) ℂ) (d : σ → ℝ) (hA : IsUnit A)
    (hd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) :
    matImPart A⁻¹ = A⁻¹ᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * A⁻¹ ∧
      matImPart A⁻¹ = A⁻¹ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * A⁻¹ᴴ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hdetH : IsUnit Aᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hdet.star
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have h3 : Aᴴ⁻¹ * Aᴴ = 1 := Matrix.nonsing_inv_mul _ hdetH
  have h4 : Aᴴ * Aᴴ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetH
  set D : Matrix (σ × Fin M) (σ × Fin M) ℂ := orbDiag (fun x => ((d x : ℝ) : ℂ)) with hD
  have hc : Aᴴ - A = (2 * Complex.I) • D := by
    rw [← neg_sub, hd, neg_smul, neg_neg]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have e1 : A⁻¹ - Aᴴ⁻¹ = A⁻¹ * (Aᴴ - A) * Aᴴ⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h4, h1, Matrix.mul_one, Matrix.one_mul]
  have e2 : A⁻¹ - Aᴴ⁻¹ = Aᴴ⁻¹ * (Aᴴ - A) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.mul_assoc Aᴴ⁻¹ A, h2, Matrix.one_mul, Matrix.mul_one]
  rw [matImPart, Matrix.conjTranspose_nonsing_inv]
  constructor
  · rw [e2, hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hI, one_smul]
  · rw [e1, hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hI, one_smul]

/-- On a branch of Proposition 5.1, with `τ = 1 - s`, `D = Im z + τ S Im g` and `h = (τ + Im z)^{-1/2}`: the matrix
`A = H' - z - τ diag(S g)` is invertible, `A - A^* = -2i diag(D)`, `D ≥ Im z + (9/10) τ S Im g₀` and `D ≥ (9/10) R⁻¹ h⁻²`. The
hypotheses on `g₀` are conclusions of the basic bounds: `S Im g₀ ≥ R⁻¹` and `|Im g - Im g₀| ≤ Im g₀ / (10 R)`, `R ≥ 1`. -/
lemma shiftedArg_ward (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (hH' : H'.IsHermitian) (S : Matrix σ σ ℝ)
    (hS : ∀ x y, 0 ≤ S x y) {s : ℝ} (hs : s ≤ 1) {z : ℂ} (hz : 0 ≤ z.im) (g₀ g : σ → ℂ)
    (hg : M4.IsStabilityBranch H' S s z g) {R : ℝ} (hR : 1 ≤ R) (hW : ∀ x, R⁻¹ ≤ (S *ᵥ fun y => (g₀ y).im) x)
    (hclose : ∀ x, |(g x).im - (g₀ x).im| ≤ (g₀ x).im / (10 * R)) :
    IsUnit (shiftedArg H' S s z g) ∧
      shiftedArg H' S s z g - (shiftedArg H' S s z g)ᴴ = (-(2 * Complex.I)) •
        orbDiag (fun x => ((z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x : ℝ) : ℂ)) ∧
      (∀ x, z.im + (1 - s) * (9 / 10 * (S *ᵥ fun y => (g₀ y).im) x) ≤
        z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) ∧
      ∀ x, 9 / 10 * R⁻¹ * (heightLength (1 - s) z.im ^ 2)⁻¹ ≤ z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
  have hR0 : 0 < R := by linarith
  have hτ0 : (0 : ℝ) ≤ 1 - s := by linarith
  have hg9 : ∀ x, 9 / 10 * (g₀ x).im ≤ (g x).im := by
    intro x
    have h1 := hclose x
    have h2 : 0 ≤ (g₀ x).im := by
      have h4 := mul_nonneg ((abs_nonneg _).trans h1) (show 0 ≤ 10 * R by positivity)
      rwa [div_mul_cancel₀ _ (by positivity : (10 * R) ≠ 0)] at h4
    have h3 : (g₀ x).im / (10 * R) ≤ (g₀ x).im / 10 := div_le_div_of_nonneg_left h2 (by norm_num) (by linarith)
    have := (abs_le.1 (h1.trans h3)).1
    linarith
  have hSg : ∀ x, 9 / 10 * (S *ᵥ fun y => (g₀ y).im) x ≤ (S *ᵥ fun y => (g y).im) x := by
    intro x
    change 9 / 10 * (∑ y, S x y * (g₀ y).im) ≤ ∑ y, S x y * (g y).im
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg9 y) (hS x y)
  have hDτ : ∀ x, z.im + (1 - s) * (9 / 10 * (S *ᵥ fun y => (g₀ y).im) x) ≤
      z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := fun x =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSg x) hτ0)
  refine ⟨?_, ?_, hDτ, fun x => ?_⟩
  · rcases hg with h1 | h1
    · exact h1.2.1.1
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h1.1
      rw [hzr]
      exact h1.2.2.1.1
  · have hSv : ∀ x, (cplx S *ᵥ g) x - star ((cplx S *ᵥ g) x) =
        2 * Complex.I * (((S *ᵥ fun y => (g y).im) x : ℝ) : ℂ) := by
      intro x
      have : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
        simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
      rw [Complex.star_def, Complex.sub_conj, this]
      push_cast
      ring
    have hz : z - star z = 2 * Complex.I * (z.im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    ext i j
    simp only [shiftedArg, orbDiag, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      star_sub, star_mul']
    rw [hH'.apply i j]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, star_one, mul_one]
      have hτs : star (((1 - s : ℝ)) : ℂ) = (((1 - s : ℝ)) : ℂ) := Complex.conj_ofReal _
      rw [hτs]
      simp only [Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination (-1 : ℂ) * hz - ((1 - s : ℝ) : ℂ) * hSv i.1
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij.symm, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ hij.symm]
      simp [Matrix.diagonal_apply_ne _ hij]
  · have hsum : 0 ≤ 1 - s + z.im := by linarith
    have hh : (heightLength (1 - s) z.im ^ 2)⁻¹ = 1 - s + z.im := by
      rcases hsum.eq_or_lt with h0 | h0
      · rw [heightLength, ← h0, Real.zero_rpow (by norm_num)]
        simp
      · rw [heightLength, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le]
        norm_num
    rw [hh]
    refine le_trans ?_ (hDτ x)
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h1 : 9 / 10 * R⁻¹ * z.im ≤ z.im := mul_le_of_le_one_left hz (by linarith)
    have h2 : (1 - s) * (9 / 10 * R⁻¹) ≤ (1 - s) * (9 / 10 * (S *ᵥ fun y => (g₀ y).im) x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hW x) (by norm_num)) hτ0
    linarith

end QD.Lib
