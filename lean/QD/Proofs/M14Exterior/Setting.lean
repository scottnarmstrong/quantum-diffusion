module

public import QD.Defs.M5.Gaussian
public import QD.Lib.SchurComplement
public import QD.Lib.CompressResolvent
public import QD.Lib.CountFrames

/-!
# Lemma 19.6: the setting

§19.2 ("Let `G^e` be the inverse obtained by deleting the rows and columns of `𝖢` before inversion").
Deleting the coordinates `D` before inversion is the same as cutting the couplings between `D` and `Dᶜ` (`decouple D H`): on
`Dᶜ` its resolvent is the deleted resolvent (`resolvent_decouple`). The cut matrix of a Gaussian matrix is Gaussian, with the
cut standard deviations (`map_decouple`). Counts of eigenvalues do not see a relabelling of the coordinates
(`eigCountAtLeast_submatrix_equiv`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.M14Exterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `H` with the entries between `D` and `Dᶜ` set to zero. -/
def decouple (D : Finset ι) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => if (a ∈ D ↔ b ∈ D) then H a b else 0

/-- The standard deviations with the couplings between `D` and `Dᶜ` set to zero. -/
def decoupleSd (D : Finset ι) (sd : ι → ι → ℝ) : ι → ι → ℝ :=
  fun a b => if (a ∈ D ↔ b ∈ D) then sd a b else 0

omit [Fintype ι] in
lemma isHermitian_decouple (D : Finset ι) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (decouple D H).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [decouple, Matrix.of_apply]
  by_cases h : (a ∈ D ↔ b ∈ D)
  · rw [ite_eq_left h, ite_eq_left h.symm, hH.apply]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, star_zero]

lemma compress_decouple (D : Finset ι) (H : Matrix ι ι ℂ) : compress (decouple D H) Dᶜ = compress H Dᶜ := by
  ext a b
  have ha : (a : ι) ∉ D := Finset.mem_compl.1 a.2
  have hb : (b : ι) ∉ D := Finset.mem_compl.1 b.2
  simp [compress, rectBlock, decouple, ha, hb]

/-- On `Dᶜ` the resolvent of the cut matrix is the deleted resolvent. -/
lemma resolvent_decouple (D : Finset ι) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (a b : (Dᶜ : Finset ι)) : matResolvent (decouple D H) z a b = deletedResolvent H z D a b := by
  have hH' := isHermitian_decouple D hH
  have hB : rectBlock (decouple D H) Dᶜ Dᶜᶜ = 0 := by
    ext r s
    have hr : (r : ι) ∉ D := Finset.mem_compl.1 r.2
    have hs : (s : ι) ∈ D := by simpa using s.2
    simp [rectBlock, decouple, hr, hs]
  have hK : compressionInverse (decouple D H) z Dᶜ = compress H Dᶜ - z • (1 : Matrix (Dᶜ : Finset ι) _ ℂ) := by
    rw [QD.Lib.SchurComplement.schur Dᶜ hH' hz, hB, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      compress_decouple]
  have hu := QD.Lib.CompressResolvent.isUnit_compress_resolvent Dᶜ hH' hz
  have hY : compressedResolvent (decouple D H) z Dᶜ = deletedResolvent H z D := by
    rw [deletedResolvent, matResolvent, ← hK, compressionInverse,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  have h := congrFun (congrFun hY a) b
  simpa [compressedResolvent, compress, rectBlock] using h

omit [Fintype ι] in
lemma decouple_gaussMatOfNoise (D : Finset ι) (sd : ι → ι → ℝ) (g : ι × ι → ℝ) :
    decouple D (gaussMatOfNoise sd g) = gaussMatOfNoise (decoupleSd D sd) g := by
  ext a b
  by_cases h : (a ∈ D ↔ b ∈ D) <;> simp [decouple, decoupleSd, gaussMatOfNoise, h]

omit [Fintype ι] in
lemma measurable_decouple (D : Finset ι) : Measurable (decouple D) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  by_cases h : (a ∈ D ↔ b ∈ D)
  · simp only [decouple, Matrix.of_apply, ite_eq_left h]
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)
  · simp only [decouple, Matrix.of_apply, ite_eq_right h]
    exact measurable_const

/-- The law of the cut matrix. -/
lemma map_decouple (D : Finset ι) (sd : ι → ι → ℝ) :
    (gaussMatLaw sd).map (decouple D) = gaussMatLaw (decoupleSd D sd) := by
  have hg : Measurable (gaussMatOfNoise (ι := ι) sd) := by
    refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
    unfold gaussMatOfNoise
    fun_prop
  rw [gaussMatLaw, gaussMatLaw, Measure.map_map (measurable_decouple D) hg]
  congr 1
  funext g
  exact decouple_gaussMatOfNoise D sd g

/-! ### Relabelling the coordinates -/

/-- A count of eigenvalues passes to a relabelling of the coordinates. -/
lemma eigCountAtLeast_le_submatrix_equiv {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : n' ≃ n) (t : ℝ) :
    eigCountAtLeast A t ≤ eigCountAtLeast (A.submatrix e e) t := by
  obtain ⟨V, hV, d, hd, hAV⟩ := QD.Lib.CountFrames.exists_frame_of_count hA (le_refl (eigCountAtLeast A t))
  set V' := V.submatrix e id with hV'
  have hV'V' : V'ᴴ * V' = 1 := by
    rw [hV', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ id e id, hV, Matrix.submatrix_id_id]
  have hform : V'ᴴ * A.submatrix e e * V' = Vᴴ * A * V := by
    rw [hV', Matrix.conjTranspose_submatrix]
    have e1 : (Vᴴ).submatrix id e * A.submatrix e e = (Vᴴ * A).submatrix id e := by
      rw [← Matrix.submatrix_mul_equiv (Vᴴ) A id e e]
    rw [e1, Matrix.submatrix_mul_equiv _ _ id e id, Matrix.submatrix_id_id]
  refine QD.Lib.CountFrames.count_of_isometry (hA.submatrix e) V' hV'V' ?_
  rw [hform, Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.smul_one_eq_diagonal,
    Matrix.diagonal_sub]
  exact Matrix.PosSemidef.diagonal fun i => by
    simpa using Complex.zero_le_real.2 (sub_nonneg.2 (hd i))

lemma eigCountAtLeast_submatrix_equiv {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : n' ≃ n) (t : ℝ) :
    eigCountAtLeast (A.submatrix e e) t = eigCountAtLeast A t := by
  refine le_antisymm ?_ (eigCountAtLeast_le_submatrix_equiv hA e t)
  have h := eigCountAtLeast_le_submatrix_equiv (hA.submatrix e) e.symm t
  simpa [Matrix.submatrix_submatrix] using h

omit [Fintype ι] [DecidableEq ι] in
lemma matImPart_submatrix {n : Type*} (A : Matrix ι ι ℂ) (f : n → ι) :
    matImPart (A.submatrix f f) = (matImPart A).submatrix f f := by
  ext i j
  simp [matImPart, Matrix.conjTranspose_apply]

end QD.M14Exterior
