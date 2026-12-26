module

public import QD.Lib.SchurComplement
public import QD.Lib.ImaginaryTools

/-!
# Invertibility of a compressed resolvent

Moved verbatim from `QD/Proofs/M5ImaginaryClaim.lean`: for Hermitian `H` and `Im z > 0`, every compression `𝒴_{𝓘𝓘}` of the
resolvent is invertible.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.Lib.CompressResolvent

open QD.Lib.SchurComplement QD.Lib.ImaginaryTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ} (I : Finset ι)

lemma isUnit_compress_resolvent (hH : H.IsHermitian) (hz : 0 < z.im) :
    IsUnit (compressedResolvent H z I) := by
  set R := (H - z • (1 : Matrix ι ι ℂ))⁻¹ with hR
  have hRu : IsUnit R := Matrix.isUnit_nonsing_inv_iff.2 (isUnit_sub_smul hH hz)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  rw [← sub_eq_zero]
  have h0 : compressedResolvent H z I *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  generalize v - w = u at h0 ⊢
  have hY : compressedResolvent H z I = (incl I)ᴴ * R * incl I := compress_eq I R
  have hIm : matImPart (compressedResolvent H z I) *ᵥ u = (2 * Complex.I)⁻¹ •
      (-((compressedResolvent H z I)ᴴ *ᵥ u)) := by
    rw [matImPart, Matrix.smul_mulVec, Matrix.sub_mulVec, h0, zero_sub]
  have h1 : star u ⬝ᵥ (matImPart (compressedResolvent H z I) *ᵥ u) = 0 := by
    rw [hIm, dotProduct_smul, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, h0, star_zero,
      zero_dotProduct, neg_zero, smul_zero]
  have h2 : matImPart (compressedResolvent H z I) = (z.im : ℂ) • ((R * incl I)ᴴ * (R * incl I)) := by
    have e : matImPart (compressedResolvent H z I) = (incl I)ᴴ * matImPart R * incl I := matImPart_compress I R
    rw [e, (matImPart_resolvent hH hz).1, ← hR]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h2, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, smul_eq_zero] at h1
  have h3 : (R * incl I) *ᵥ u = 0 :=
    dotProduct_star_self_eq_zero.1 (h1.resolve_left (by exact_mod_cast hz.ne'))
  rw [← Matrix.mulVec_mulVec] at h3
  have h4 : incl I *ᵥ u = 0 :=
    Matrix.mulVec_injective_iff_isUnit.2 hRu (by rw [h3, Matrix.mulVec_zero])
  have h5 := congrArg ((incl I)ᴴ *ᵥ ·) h4
  simpa only [Matrix.mulVec_mulVec, incl_conjTranspose_mul_incl, Matrix.one_mulVec, Matrix.mulVec_zero] using h5

end QD.Lib.CompressResolvent
