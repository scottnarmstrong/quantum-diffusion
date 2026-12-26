module

public import QD.Defs.M5.Gaussian

/-!
# The Schur formula (9.7) for a compression of the resolvent

§9.2: block multiplication gives the Schur formula for `𝒦 = Y⁻¹`, hence `Γ = -Im 𝒦` depends only
on the entries of `H` outside the block `I × I`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.SchurComplement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {z : ℂ} (I : Finset ι)

/-- `H - z` is invertible for Hermitian `H` and `Im z > 0`. -/
lemma isUnit_sub_smul (hH : H.IsHermitian) (hz : 0 < z.im) : IsUnit (H - z • (1 : Matrix ι ι ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  rw [← sub_eq_zero]
  have h0 : (H - z • (1 : Matrix ι ι ℂ)) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  generalize v - w = u at h0 ⊢
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have h1 := hH.im_star_dotProduct_mulVec_self u
  rw [h0, dotProduct_smul, smul_eq_mul] at h1
  have h2 : (star u ⬝ᵥ u).im = 0 :=
    (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg u)).2.symm
  have h3 : z.im * (star u ⬝ᵥ u).re = 0 := by
    simpa only [RCLike.im_to_complex, Complex.mul_im, h2, mul_zero, zero_add] using h1
  have h4 : (star u ⬝ᵥ u).re = 0 := (mul_eq_zero.1 h3).resolve_left hz.ne'
  exact dotProduct_star_self_eq_zero.1 (Complex.ext h4 h2)

omit [Fintype ι] in
lemma compress_sub_smul (A : Matrix ι ι ℂ) (J : Finset ι) (w : ℂ) :
    compress (A - w • (1 : Matrix ι ι ℂ)) J = compress A J - w • (1 : Matrix J J ℂ) := by
  ext i j
  simp [compress, rectBlock, Matrix.one_apply]

lemma rectBlock_mul_split {J K : Finset ι} (A B : Matrix ι ι ℂ) :
    rectBlock (A * B) J K = rectBlock A J I * rectBlock B I K + rectBlock A J Iᶜ * rectBlock B Iᶜ K := by
  ext i j
  simp only [rectBlock, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [Finset.sum_coe_sort I (fun k => A i k * B k j), Finset.sum_coe_sort Iᶜ (fun k => A i k * B k j),
    Finset.sum_add_sum_compl]

omit [Fintype ι] in
lemma rectBlock_sub_smul_off {J K : Finset ι} (hJK : ∀ i ∈ J, i ∉ K) (A : Matrix ι ι ℂ) (w : ℂ) :
    rectBlock (A - w • (1 : Matrix ι ι ℂ)) J K = rectBlock A J K := by
  ext i j
  have h : (i : ι) ≠ (j : ι) := fun e => hJK i i.2 (e ▸ j.2)
  simp [rectBlock, h]

/-- (9.7). -/
lemma schur (hH : H.IsHermitian) (hz : 0 < z.im) :
    compressionInverse H z I =
      compress H I - z • (1 : Matrix I I ℂ) - rectBlock H I Iᶜ * deletedResolvent H z I * rectBlock H Iᶜ I := by
  set A := H - z • (1 : Matrix ι ι ℂ) with hA
  set R := A⁻¹ with hR
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (isUnit_sub_smul hH hz)
  have h1 : A * R = 1 := Matrix.mul_nonsing_inv A hu
  have hD : IsUnit (compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sub_smul (hH.submatrix _) hz)
  have hAD : rectBlock A Iᶜ Iᶜ = compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ) :=
    compress_sub_smul H Iᶜ z
  have hAI : rectBlock A I I = compress H I - z • (1 : Matrix I I ℂ) := compress_sub_smul H I z
  have hB : rectBlock A I Iᶜ = rectBlock H I Iᶜ :=
    rectBlock_sub_smul_off (fun i hi h => Finset.mem_compl.1 h hi) H z
  have hC : rectBlock A Iᶜ I = rectBlock H Iᶜ I :=
    rectBlock_sub_smul_off (fun i hi => Finset.mem_compl.1 hi) H z
  have e1 : (compress H I - z • (1 : Matrix I I ℂ)) * rectBlock R I I + rectBlock H I Iᶜ * rectBlock R Iᶜ I = 1 := by
    rw [← hAI, ← hB, ← rectBlock_mul_split, h1]
    exact Matrix.submatrix_one _ Subtype.val_injective
  have e2 : rectBlock H Iᶜ I * rectBlock R I I +
      (compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ)) * rectBlock R Iᶜ I = 0 := by
    rw [← hAD, ← hC, ← rectBlock_mul_split, h1]
    ext i j
    have h : (i : ι) ≠ (j : ι) := fun e => Finset.mem_compl.1 i.2 (e ▸ j.2)
    simp [rectBlock, h]
  have e3 : rectBlock R Iᶜ I = -(deletedResolvent H z I * (rectBlock H Iᶜ I * rectBlock R I I)) := by
    have := congrArg (fun X => deletedResolvent H z I * X) (eq_neg_of_add_eq_zero_right e2)
    simpa only [deletedResolvent, matResolvent, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hD, Matrix.one_mul] using this
  refine Matrix.inv_eq_left_inv ?_
  change _ * rectBlock R I I = 1
  rw [e3, Matrix.mul_neg, ← sub_eq_add_neg] at e1
  rw [Matrix.sub_mul]
  simp only [Matrix.mul_assoc] at e1 ⊢
  exact e1

/-- `Γ` depends only on the exterior entries. -/
lemma gamma_eq_of_exterior (hH : H.IsHermitian) (hz : 0 < z.im) {H₂ : Matrix ι ι ℂ} (hH₂ : H₂.IsHermitian)
    (h : exteriorEntries I H = exteriorEntries I H₂) : compressionGamma H z I = compressionGamma H₂ z I := by
  have hext : ∀ i j : ι, ¬ (i ∈ I ∧ j ∈ I) → H i j = H₂ i j := fun i j hij => congrFun h ⟨(i, j), hij⟩
  have hB : rectBlock H I Iᶜ = rectBlock H₂ I Iᶜ := by
    ext i j
    exact hext _ _ fun c => Finset.mem_compl.1 j.2 c.2
  have hC : rectBlock H Iᶜ I = rectBlock H₂ Iᶜ I := by
    ext i j
    exact hext _ _ fun c => Finset.mem_compl.1 i.2 c.1
  have hD : compress H Iᶜ = compress H₂ Iᶜ := by
    ext i j
    exact hext _ _ fun c => Finset.mem_compl.1 i.2 c.1
  have key : ∀ (G : Matrix ι ι ℂ), G.IsHermitian → ∀ X : Matrix I I ℂ,
      matImPart (compress G I - z • (1 : Matrix I I ℂ) - X) = matImPart (-(z • (1 : Matrix I I ℂ)) - X) := by
    intro G hG X
    have hc : (compress G I)ᴴ = compress G I := (hG.submatrix _).eq
    rw [matImPart, matImPart]
    congr 1
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, hc]
    abel
  rw [compressionGamma, compressionGamma, schur I hH hz, schur I hH₂ hz, key H hH, key H₂ hH₂]
  simp only [deletedResolvent, hB, hC, hD]

end QD.Lib.SchurComplement
