module

public import QD.Proofs.M14Exterior.Setting
public import QD.Lib.ImaginaryTools

/-!
# Lemma 19.6: counts under compressions and relabellings

A count of eigenvalues of a compression is at most the count of the whole matrix
(`eigCountAtLeast_conj_le`), so it grows with the set (`eigCountAtLeast_compress_mono`); it is unchanged when the same
entries are indexed differently (`eigCountAtLeast_compress_map`, `eigCountAtLeast_compress_compress`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Exterior

open QD.Lib.ImaginaryTools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A count of the compression `Eᴴ A E` by an isometry is at most the count of `A`. -/
lemma eigCountAtLeast_conj_le {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1) (t : ℝ) : eigCountAtLeast (Eᴴ * A * E) t ≤ eigCountAtLeast A t := by
  have hA' : (Eᴴ * A * E).IsHermitian := by
    simpa [Matrix.mul_assoc] using Matrix.isHermitian_conjTranspose_mul_mul E hA
  suffices h : ∀ q, q ≤ eigCountAtLeast (Eᴴ * A * E) t → q ≤ eigCountAtLeast A t from h _ le_rfl
  intro q hq
  obtain ⟨V, hV, d, hd, hAV⟩ := QD.Lib.CountFrames.exists_frame_of_count hA' hq
  refine QD.Lib.CountFrames.count_of_isometry hA (E * V) ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, hV]
  · have e : (E * V)ᴴ * A * (E * V) = Vᴴ * ((Eᴴ * A * E) * V) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, hAV, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => by
      simpa using Complex.zero_le_real.2 (sub_nonneg.2 (hd i))

/-- The inclusion of `X` into `S`. -/
def inclIn (X S : Finset ι) : Matrix S X ℂ :=
  Matrix.of fun s x => if (s : ι) = x then 1 else 0

omit [Fintype ι] in
lemma inclIn_conj (A : Matrix ι ι ℂ) {X S : Finset ι} (h : X ⊆ S) :
    (inclIn X S)ᴴ * compress A S * inclIn X S = compress A X := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inclIn, Matrix.of_apply, compress, rectBlock,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single ⟨y, h y.2⟩]
  · rw [Finset.sum_eq_single ⟨x, h x.2⟩]
    · simp
    · intro s _ hs
      have : (s : ι) ≠ x := fun e => hs (Subtype.ext e)
      simp [this]
    · simp
  · intro s _ hs
    have : (s : ι) ≠ y := fun e => hs (Subtype.ext e)
    simp [this]
  · simp

omit [Fintype ι] in
lemma inclIn_isometry {X S : Finset ι} (h : X ⊆ S) : (inclIn X S)ᴴ * inclIn X S = 1 := by
  have e := inclIn_conj (1 : Matrix ι ι ℂ) h
  have e1 : compress (1 : Matrix ι ι ℂ) S = 1 := Matrix.submatrix_one _ Subtype.val_injective
  have e2 : compress (1 : Matrix ι ι ℂ) X = 1 := Matrix.submatrix_one _ Subtype.val_injective
  rw [e1, Matrix.mul_one, e2] at e
  exact e

omit [Fintype ι] in
/-- The count of a compression grows with the set. -/
lemma eigCountAtLeast_compress_mono {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {X S : Finset ι} (h : X ⊆ S) (t : ℝ) :
    eigCountAtLeast (compress A X) t ≤ eigCountAtLeast (compress A S) t := by
  rw [← inclIn_conj A h]
  exact eigCountAtLeast_conj_le (hA.submatrix _) _ (inclIn_isometry h) t

/-- The relabelling of a set of coordinates along an embedding. -/
noncomputable def mapEquiv {κ : Type*} (g : κ ↪ ι) (K : Finset κ) : (K.map g) ≃ K where
  toFun x := ⟨(Finset.mem_map.1 x.2).choose, (Finset.mem_map.1 x.2).choose_spec.1⟩
  invFun y := ⟨g y, Finset.mem_map_of_mem g y.2⟩
  left_inv x := Subtype.ext (Finset.mem_map.1 x.2).choose_spec.2
  right_inv y := Subtype.ext (g.injective (Finset.mem_map.1 (Finset.mem_map_of_mem g y.2)).choose_spec.2)

omit [Fintype ι] [DecidableEq ι] in
lemma mapEquiv_symm_apply {κ : Type*} (g : κ ↪ ι) (K : Finset κ) (y : K) : ((mapEquiv g K).symm y : ι) = g y :=
  rfl

omit [Fintype ι] in
/-- A compression along an embedding: the same entries. -/
lemma eigCountAtLeast_compress_map {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (g : κ ↪ ι) (B : Matrix κ κ ℂ) (hAB : ∀ a b, A (g a) (g b) = B a b) (K : Finset κ) (t : ℝ) :
    eigCountAtLeast (compress B K) t = eigCountAtLeast (compress A (K.map g)) t := by
  have e : compress B K = (compress A (K.map g)).submatrix (mapEquiv g K).symm (mapEquiv g K).symm := by
    ext a b
    simp only [compress, rectBlock, Matrix.submatrix_apply, mapEquiv_symm_apply, hAB]
  rw [e]
  exact eigCountAtLeast_submatrix_equiv (hA.submatrix _) (mapEquiv g K).symm t

omit [Fintype ι] in
/-- The compression of a compression. -/
lemma eigCountAtLeast_compress_compress {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (O : Finset ι) (I : Finset O)
    (t : ℝ) : eigCountAtLeast (compress (compress A O) I) t =
      eigCountAtLeast (compress A (I.map (Function.Embedding.subtype _))) t :=
  eigCountAtLeast_compress_map hA (Function.Embedding.subtype _) (compress A O) (fun _ _ => rfl) I t

end QD.M14Exterior
