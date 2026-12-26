module

public import QD.Defs.M5.Linear
public import QD.Lib.SchurComplement

/-!
# Imaginary parts: of a resolvent, of a compression, and their symmetry

§9, §9.2: `Im 𝒴 = (Im z) 𝒴^*𝒴 = (Im z) 𝒴𝒴^*`, the inclusion of a set of coordinates and the
compression through it. Used by `M5ImaginaryClaim`, `M5ChoicesClaim`, Lemma 9.11 and Lemma 9.10.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.ImaginaryTools

open QD.Lib.SchurComplement

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ} (I : Finset ι)

omit [Fintype ι] in
lemma conjTranspose_sub_smul (hH : H.IsHermitian) :
    (H - z • (1 : Matrix ι ι ℂ))ᴴ = H - star z • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]

lemma two_I_inv_mul (z : ℂ) : (2 * Complex.I)⁻¹ * (z - star z) = (z.im : ℂ) := by
  rw [Complex.star_def, Complex.sub_conj]
  push_cast
  field_simp

/-- `Im 𝒴 = (Im z) 𝒴^*𝒴 = (Im z) 𝒴𝒴^*`. -/
lemma matImPart_resolvent (hH : H.IsHermitian) (hz : 0 < z.im) :
    let R := (H - z • (1 : Matrix ι ι ℂ))⁻¹
    matImPart R = (z.im : ℂ) • (Rᴴ * R) ∧ matImPart R = (z.im : ℂ) • (R * Rᴴ) := by
  intro R
  set A := H - z • (1 : Matrix ι ι ℂ) with hA
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (isUnit_sub_smul hH hz)
  have h1 : A * R = 1 := Matrix.mul_nonsing_inv A hu
  have h2 : R * A = 1 := Matrix.nonsing_inv_mul A hu
  have h3 : Aᴴ * Rᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  have h4 : Rᴴ * Aᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have hd : Aᴴ - A = (z - star z) • (1 : Matrix ι ι ℂ) := by
    rw [hA, conjTranspose_sub_smul hH, sub_smul]
    abel
  have e1 : R - Rᴴ = (z - star z) • (Rᴴ * R) := by
    have : Rᴴ * (Aᴴ - A) * R = R - Rᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← this, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have e2 : R - Rᴴ = (z - star z) • (R * Rᴴ) := by
    have : R * (Aᴴ - A) * Rᴴ = R - Rᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one]
    rw [← this, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  constructor
  · rw [matImPart, e1, smul_smul, two_I_inv_mul]
  · rw [matImPart, e2, smul_smul, two_I_inv_mul]

/-- The inclusion of the coordinates `I`. -/
def incl : Matrix ι I ℂ :=
  (1 : Matrix ι ι ℂ).submatrix id Subtype.val

lemma compress_eq (A : Matrix ι ι ℂ) : compress A I = (incl I)ᴴ * A * incl I := by
  rw [incl, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  ext i j
  simp [compress, rectBlock, Matrix.mul_apply, Matrix.one_apply]

lemma incl_conjTranspose_mul_incl : (incl I)ᴴ * incl I = 1 := by
  have h := compress_eq I 1
  rw [Matrix.mul_one] at h
  rw [← h]
  exact Matrix.submatrix_one _ Subtype.val_injective

/-- `Im Y = (Im z) (𝒴 E)^*(𝒴 E)`, and in the other order, for the compression `Y = E^* 𝒴 E`. -/
lemma matImPart_compress (A : Matrix ι ι ℂ) : matImPart (compress A I) = (incl I)ᴴ * matImPart A * incl I := by
  simp only [matImPart, compress_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end Schur

section Hermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_matImPart (B : Matrix ι ι ℂ) : (matImPart B).IsHermitian := by
  unfold Matrix.IsHermitian matImPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, star_inv₀, star_mul',
    Complex.star_def, Complex.conj_I, map_ofNat, mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]

end Hermitian

end QD.Lib.ImaginaryTools
