module

public import QD.Defs.M5.Gaussian
public import QD.Lib.SchurComplement
public import QD.Lib.ImaginaryTools
public import QD.Lib.MatrixBasics

/-!
# Deleting coordinates by decoupling them

The resolvent of the matrix with a set `I` of coordinates deleted (`𝒴°`, `𝒴^{(x)}`, Lemma 9.11, proof of Proposition 9.2) is
read, on the remaining coordinates, off the resolvent of the matrix whose entries in the rows and columns of `I` are set to zero.
This keeps a single index type. The Schur formula on `I` ((9.7)) in this form, and the imaginary part of its quadratic form.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M5Directions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with the coordinates `I` decoupled: its entries in a row or a column of `I` are set to zero. -/
def decouple (H : Matrix ι ι ℂ) (I : Finset ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if a ∈ I ∨ b ∈ I then 0 else H a b

omit [Fintype ι] in
lemma decouple_apply (H : Matrix ι ι ℂ) (I : Finset ι) (a b : ι) :
    decouple H I a b = if a ∈ I ∨ b ∈ I then 0 else H a b := rfl

omit [Fintype ι] in
lemma isHermitian_decouple {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (I : Finset ι) : (decouple H I).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [decouple_apply]
  by_cases h : b ∈ I ∨ a ∈ I
  · have h' : a ∈ I ∨ b ∈ I := h.symm
    simp only [h, h', ↓reduceIte, star_zero]
  · have h' : ¬(a ∈ I ∨ b ∈ I) := fun h' => h h'.symm
    simp only [h, h', ↓reduceIte]
    exact hH.apply a b

omit [Fintype ι] in
lemma decouple_decouple (H : Matrix ι ι ℂ) (I J : Finset ι) : decouple (decouple H I) J = decouple H (I ∪ J) := by
  ext a b
  simp only [decouple_apply, Finset.mem_union]
  by_cases h1 : a ∈ I <;> by_cases h2 : b ∈ I <;> by_cases h3 : a ∈ J <;> by_cases h4 : b ∈ J <;> simp [h1, h2, h3, h4]

omit [Fintype ι] in
/-- The Gaussian matrix of a noise, decoupled, is the Gaussian matrix with the decoupled standard deviations. -/
lemma decouple_gaussMatOfNoise (sd : ι → ι → ℝ) (I : Finset ι) (g : ι × ι → ℝ) :
    decouple (gaussMatOfNoise sd g) I = gaussMatOfNoise (fun a b => if a ∈ I ∨ b ∈ I then 0 else sd a b) g := by
  ext a b
  simp only [decouple_apply, gaussMatOfNoise]
  split_ifs <;> simp

/-- On the remaining coordinates, the resolvent of the decoupled matrix is the resolvent with `I` deleted. -/
lemma resolvent_decouple {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (I : Finset ι) {a b : ι}
    (ha : a ∉ I) (hb : b ∉ I) :
    matResolvent (decouple H I) z a b = deletedResolvent H z I ⟨a, Finset.mem_compl.2 ha⟩ ⟨b, Finset.mem_compl.2 hb⟩ := by
  classical
  set Y := deletedResolvent H z I with hY
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set X : Matrix ι ι ℂ := Matrix.of fun c d =>
    if h : c ∉ I ∧ d ∉ I then Y ⟨c, Finset.mem_compl.2 h.1⟩ ⟨d, Finset.mem_compl.2 h.2⟩
    else if c = d then -z⁻¹ else 0 with hX
  have hD : IsUnit (compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul (hH.submatrix _) hz)
  have hYinv : (compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ)) * Y = 1 := by
    rw [hY, deletedResolvent, matResolvent]
    exact Matrix.mul_nonsing_inv _ hD
  have hmul : (decouple H I - z • (1 : Matrix ι ι ℂ)) * X = 1 := by
    ext c d
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hc : c ∈ I
    · rw [Finset.sum_eq_single c]
      · by_cases hcd : c = d
        · subst hcd
          simp [decouple_apply, hc, hX, hz0]
        · simp [decouple_apply, hc, hX, hcd]
      · intro e _ he
        simp [decouple_apply, hc, Ne.symm he]
      · simp
    · by_cases hd : d ∈ I
      · rw [Finset.sum_eq_single d]
        · have hcd : c ≠ d := fun h => hc (h ▸ hd)
          simp [decouple_apply, hd, hX, hcd]
        · intro e _ he
          have : X e d = 0 := by simp [hX, hd, he]
          rw [this, mul_zero]
        · simp
      · have h1 := congrFun (congrFun hYinv ⟨c, Finset.mem_compl.2 hc⟩) ⟨d, Finset.mem_compl.2 hd⟩
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        have h2 : ∑ e, (decouple H I - z • (1 : Matrix ι ι ℂ)) c e * X e d =
            ∑ e ∈ Iᶜ, (decouple H I - z • (1 : Matrix ι ι ℂ)) c e * X e d := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
          have he' : e ∈ I := by simpa using he
          have hce : c ≠ e := fun h => hc (h ▸ he')
          simp [decouple_apply, he', hce]
        rw [h2, ← Finset.sum_coe_sort Iᶜ]
        have h3 : (if (⟨c, Finset.mem_compl.2 hc⟩ : (Iᶜ : Finset ι)) = ⟨d, Finset.mem_compl.2 hd⟩ then (1 : ℂ) else 0) =
            if c = d then 1 else 0 := by
          simp only [Subtype.mk.injEq]
        rw [← h3, ← h1]
        refine Finset.sum_congr rfl fun e _ => ?_
        have he : (e : ι) ∉ I := Finset.mem_compl.1 e.2
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, decouple_apply, hc, he, or_self, ite_false,
          compress, rectBlock, Matrix.submatrix_apply, hX, Matrix.of_apply, smul_eq_mul, Subtype.ext_iff, hd,
          not_false_eq_true, and_self, dite_true]
  have hG : matResolvent (decouple H I) z = X := by
    rw [matResolvent]
    exact Matrix.inv_eq_right_inv hmul
  rw [hG]
  simp [hX, ha, hb]

/-- The columns of `I`, off `I`, applied to `u`: `𝒲 u` extended by zero. -/
def colVec (H : Matrix ι ι ℂ) (I : Finset ι) (u : I → ℂ) : ι → ℂ :=
  fun c => if c ∈ I then 0 else ∑ b : I, H c b * u b

/-- The quadratic form of the Schur complement `𝒦 = H_{II} - z - 𝒲^* 𝒴° 𝒲` ((9.7)), with the decoupled resolvent. -/
lemma form_compressionInverse {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (I : Finset ι)
    (u : I → ℂ) :
    star u ⬝ᵥ (compressionInverse H z I *ᵥ u) = star u ⬝ᵥ (compress H I *ᵥ u) - z * (star u ⬝ᵥ u) -
      star (colVec H I u) ⬝ᵥ (matResolvent (decouple H I) z *ᵥ colVec H I u) := by
  classical
  set G := matResolvent (decouple H I) z with hG
  set w := colVec H I u with hw
  rw [QD.Lib.SchurComplement.schur I hH hz, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hB : star u ᵥ* rectBlock H I Iᶜ = fun c : (Iᶜ : Finset ι) => star (w c) := by
    funext c
    have hc : (c : ι) ∉ I := Finset.mem_compl.1 c.2
    simp only [Matrix.vecMul, dotProduct, rectBlock, Matrix.submatrix_apply, Pi.star_apply, hw, colVec, hc,
      ↓reduceIte, star_sum, star_mul']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hH.apply b c]
    ring
  have hC : rectBlock H Iᶜ I *ᵥ u = fun c : (Iᶜ : Finset ι) => w c := by
    funext c
    have hc : (c : ι) ∉ I := Finset.mem_compl.1 c.2
    simp only [Matrix.mulVec, dotProduct, rectBlock, Matrix.submatrix_apply, hw, colVec, hc, ↓reduceIte]
  have hY : deletedResolvent H z I *ᵥ (fun c : (Iᶜ : Finset ι) => w c) = fun c : (Iᶜ : Finset ι) => (G *ᵥ w) c := by
    funext c
    have hc : (c : ι) ∉ I := Finset.mem_compl.1 c.2
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ Iᶜ) (fun d _ hd => by
      have hd' : d ∈ I := by simpa using hd
      simp [hw, colVec, hd']), ← Finset.sum_coe_sort Iᶜ]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hG, resolvent_decouple hH hz I hc (Finset.mem_compl.1 d.2)]
  rw [hB, hC, hY]
  simp only [dotProduct]
  rw [Finset.sum_coe_sort Iᶜ (fun x => star (w x) * (G *ᵥ w) x)]
  refine Finset.sum_subset (Finset.subset_univ Iᶜ) (fun d _ hd => ?_)
  have hd' : d ∈ I := by simpa using hd
  simp [hw, colVec, hd']

/-- The form of the imaginary part of the resolvent: `v^* (Im 𝒴) v = Im z ‖𝒴 v‖²`. -/
lemma form_matImPart_resolvent {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : ι → ℂ) :
    star v ⬝ᵥ (matImPart (matResolvent H z) *ᵥ v) = ((z.im * ∑ c, ‖(matResolvent H z *ᵥ v) c‖ ^ 2 : ℝ) : ℂ) := by
  have h := (QD.Lib.ImaginaryTools.matImPart_resolvent hH hz).1
  rw [matResolvent, h, Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, QD.Lib.MatrixBasics.star_dotProduct_self, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq ι] in
/-- The imaginary part of a form is the form of the imaginary part. -/
lemma im_form_eq (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    ((star w ⬝ᵥ (A *ᵥ w)).im : ℂ) = star w ⬝ᵥ (matImPart A *ᵥ w) := by
  have hstar : star w ⬝ᵥ (Aᴴ *ᵥ w) = star (star w ⬝ᵥ (A *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [matImPart, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, hstar, smul_eq_mul,
    Complex.star_def, Complex.sub_conj]
  field_simp
  ring_nf
  simp

/-- `-Im (u^* 𝒦 u) = Im z (‖u‖² + ‖𝒴° 𝒲 u‖²)` for the Schur complement on `I` ((9.7) and the identity for the imaginary
part of an inverse, proof of Proposition 9.2). -/
lemma neg_im_form_compressionInverse {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (I : Finset ι)
    (u : I → ℂ) :
    -(star u ⬝ᵥ (compressionInverse H z I *ᵥ u)).im = z.im * ∑ b, ‖u b‖ ^ 2 +
      z.im * ∑ c, ‖(matResolvent (decouple H I) z *ᵥ colVec H I u) c‖ ^ 2 := by
  rw [form_compressionInverse hH hz I u]
  have h1 : (star u ⬝ᵥ (compress H I *ᵥ u)).im = 0 := by
    have := (hH.submatrix (Subtype.val : I → ι)).im_star_dotProduct_mulVec_self u
    simpa [compress, rectBlock] using this
  have h2 := congrArg Complex.re (im_form_eq (matResolvent (decouple H I) z) (colVec H I u))
  rw [form_matImPart_resolvent (isHermitian_decouple hH I) hz, Complex.ofReal_re, Complex.ofReal_re] at h2
  rw [Complex.sub_im, Complex.sub_im, h1, h2, QD.Lib.MatrixBasics.star_dotProduct_self, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re]
  ring

end QD.M5Directions
