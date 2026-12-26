module

public import QD.Lib.SchurComplement
public import QD.Lib.ImaginaryTools
public import QD.Lib.CompressResolvent

/-!
# Library: the imaginary part of the inverse of a compressed resolvent

 (9.8): `Γ = -Im 𝒦 ⪰ (Im z) 1` and
`Im 𝒴 = 𝒴^* Γ 𝒴 = 𝒴 Γ 𝒴^*`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.GammaImaginary

open QD.Lib.SchurComplement QD.Lib.ImaginaryTools QD.Lib.CompressResolvent

section Schur

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ} (I : Finset ι)

omit [Fintype ι] in
lemma posSemidef_one_sub_incl : (1 - incl I * (incl I)ᴴ).PosSemidef := by
  have h : 1 - incl I * (incl I)ᴴ = Matrix.diagonal fun i => if i ∈ I then (0 : ℂ) else 1 := by
    ext i j
    have hs : (incl I * (incl I)ᴴ) i j = if i ∈ I ∧ i = j then 1 else 0 := by
      change (∑ k : I, (1 : Matrix ι ι ℂ) i k * star ((1 : Matrix ι ι ℂ) j k)) = _
      rw [Finset.sum_coe_sort I (fun k => (1 : Matrix ι ι ℂ) i k * star ((1 : Matrix ι ι ℂ) j k))]
      simp only [Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
      rw [ite_and]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [Matrix.sub_apply, hs, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ I <;> simp [hi]
    · simp [hij]
  rw [h]
  refine Matrix.PosSemidef.diagonal fun i => ?_
  dsimp only [Pi.zero_apply]
  split
  · exact le_rfl
  · exact zero_le_one

/-- (9.8). -/
lemma imaginary (hH : H.IsHermitian) (hz : 0 < z.im) :
    (compressionGamma H z I - ((z.im : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef ∧
    matImPart (compressedResolvent H z I) =
      (compressedResolvent H z I)ᴴ * compressionGamma H z I * compressedResolvent H z I ∧
    matImPart (compressedResolvent H z I) =
      compressedResolvent H z I * compressionGamma H z I * (compressedResolvent H z I)ᴴ := by
  set R := (H - z • (1 : Matrix ι ι ℂ))⁻¹ with hR
  set Y := compressedResolvent H z I with hYdef
  set K := compressionInverse H z I with hKdef
  have hY : Y = (incl I)ᴴ * R * incl I := compress_eq I R
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 (isUnit_compress_resolvent I hH hz)
  have h1 : Y * K = 1 := Matrix.mul_nonsing_inv Y hu
  have h2 : K * Y = 1 := Matrix.nonsing_inv_mul Y hu
  have h3 : Kᴴ * Yᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
  have h4 : Yᴴ * Kᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
  have g1 : compressionGamma H z I = K * matImPart Y * Kᴴ := by
    have e : K * (Y - Yᴴ) * Kᴴ = -(K - Kᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h4, Matrix.mul_one, neg_sub]
    rw [compressionGamma, ← hKdef, matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, e, smul_neg]
  have g2 : compressionGamma H z I = Kᴴ * matImPart Y * K := by
    have e : Kᴴ * (Y - Yᴴ) * K = -(K - Kᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h3, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one, neg_sub]
    rw [compressionGamma, ← hKdef, matImPart, matImPart, Matrix.mul_smul, Matrix.smul_mul, e, smul_neg]
  refine ⟨?_, ?_, ?_⟩
  · set A := Rᴴ * incl I * Kᴴ with hA
    have hEA : (incl I)ᴴ * A = 1 := by
      rw [← h4, hY, hA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hG : compressionGamma H z I = (z.im : ℂ) • (Aᴴ * A) := by
      have e : matImPart Y = (incl I)ᴴ * matImPart R * incl I := matImPart_compress I R
      rw [g1, e, (matImPart_resolvent hH hz).2, ← hR, hA]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    have hsub : Aᴴ * A - 1 = Aᴴ * (1 - incl I * (incl I)ᴴ) * A := by
      have e : Aᴴ * incl I = 1 := by
        have := congrArg Matrix.conjTranspose hEA
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at this
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc Aᴴ (incl I), e, Matrix.one_mul, hEA]
    rw [hG, ← smul_sub, hsub]
    exact ((posSemidef_one_sub_incl I).conjTranspose_mul_mul_same A).smul (by exact_mod_cast hz.le)
  · rw [g2]
    simp only [← Matrix.mul_assoc, h4, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [g1]
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h3, Matrix.mul_one]

end Schur

end QD.Lib.GammaImaginary
