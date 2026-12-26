module

public import QD.Statements.Background.CauchyInterlacing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Cauchy interlacing (Poincaré separation theorem)

Proof of `QD.CauchyInterlacing.Stmt` by the Courant–Fischer variational bounds.

Adapted from `cslib-community/cslib-frontier` (commit `9e93dee72`),
`CslibFrontier/Foundations/LinearAlgebra/Matrix/CauchyInterlacing.lean`, Copyright (c) 2026 Karn Seth, released under the Apache
2.0 license: the eigenvector spans, the dimension count, and the isometric interlacing argument, restricted to `ℂ`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace
open Matrix

namespace QD.CauchyInterlacing

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℂ}

/-- The orthonormal eigenvector basis matching `eigenvalues₀`. -/
private noncomputable def basis₀ (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

private lemma norm_sq_eq (hA : A.IsHermitian) (v : EuclideanSpace ℂ n) :
    ‖v‖ ^ 2 = ∑ j, ‖(basis₀ hA).repr v j‖ ^ 2 := by
  rw [← (basis₀ hA).repr.norm_map v, EuclideanSpace.norm_sq_eq]

private lemma re_inner_eq (hA : A.IsHermitian) (v : EuclideanSpace ℂ n) :
    (⟪v, toEuclideanLin A v⟫_ℂ).re = ∑ j, hA.eigenvalues₀ j * ‖(basis₀ hA).repr v j‖ ^ 2 := by
  rw [← (basis₀ hA).repr.inner_map_map v (toEuclideanLin A v), PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (basis₀ hA).repr (toEuclideanLin A v) j = hA.eigenvalues₀ j * (basis₀ hA).repr v j :=
    (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply finrank_euclideanSpace v j
  rw [h, ← Complex.real_smul, inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The span of the eigenvectors with index in `s`. -/
private noncomputable def eigSpan (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card n))) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  Submodule.span ℂ (Set.range fun j : s => basis₀ hA j.val)

private lemma finrank_eigSpan (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card n))) :
    Module.finrank ℂ (eigSpan hA s) = s.card :=
  (finrank_span_eq_card <| (basis₀ hA).toBasis.linearIndependent.comp _ Subtype.val_injective).trans
    (Fintype.card_coe s)

private lemma repr_eq_zero (hA : A.IsHermitian) {s : Finset (Fin (Fintype.card n))} {v : EuclideanSpace ℂ n}
    (hv : v ∈ eigSpan hA s) {j : Fin (Fintype.card n)} (hj : j ∉ s) : (basis₀ hA).repr v j = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun _ _ _ hx => by simp [hx]) hv
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  simp [show j ≠ i from fun h => hj (h ▸ hi)]

private lemma re_inner_le (hA : A.IsHermitian) (k : Fin (Fintype.card n)) {v : EuclideanSpace ℂ n}
    (hv : v ∈ eigSpan hA (Finset.Ici k)) : (⟪v, toEuclideanLin A v⟫_ℂ).re ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 := by
  rw [re_inner_eq hA, norm_sq_eq hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Ici k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Ici.mp hj)) (sq_nonneg _)
  · simp [repr_eq_zero hA hv hj]

private lemma le_re_inner (hA : A.IsHermitian) (k : Fin (Fintype.card n)) {v : EuclideanSpace ℂ n}
    (hv : v ∈ eigSpan hA (Finset.Iic k)) : hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin A v⟫_ℂ).re := by
  rw [re_inner_eq hA, norm_sq_eq hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Iic k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp hj)) (sq_nonneg _)
  · simp [repr_eq_zero hA hv hj]

omit [DecidableEq n] in
/-- Two subspaces whose dimensions sum to more than `card n` intersect nontrivially. -/
private lemma exists_mem_inf {W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hdim : Fintype.card n < Module.finrank ℂ W₁ + Module.finrank ℂ W₂) :
    ∃ v : EuclideanSpace ℂ n, v ∈ W₁ ∧ v ∈ W₂ ∧ v ≠ 0 := by
  have h1 := (Submodule.finrank_le (W₁ ⊔ W₂)).trans finrank_euclideanSpace.le
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  obtain ⟨⟨v, hv1, hv2⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank ℂ ↥(W₁ ⊓ W₂))
  exact ⟨v, hv1, hv2, Submodule.coe_eq_zero.not.mpr hne⟩

/-- Interlacing for an isometric compression, with indices in `Fin`. -/
private lemma interlacing (hA : A.IsHermitian) {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (hB : (Vᴴ * A * V).IsHermitian)
    (k : Fin (Fintype.card m)) (hmn : Fintype.card m ≤ Fintype.card n)
    (i : Fin (Fintype.card n)) (hi : i.val = k.val + (Fintype.card n - Fintype.card m))
    (i' : Fin (Fintype.card n)) (hi' : i'.val = k.val) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ k ∧ hB.eigenvalues₀ k ≤ hA.eigenvalues₀ i' := by
  let L : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := toEuclideanLin V
  have hinner : ∀ u, (⟪L u, toEuclideanLin A (L u)⟫_ℂ).re = (⟪u, toEuclideanLin (Vᴴ * A * V) u⟫_ℂ).re := by
    refine fun u => congrArg Complex.re ?_
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, star_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_comm]
  have hnorm : ∀ u : EuclideanSpace ℂ m, ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    have h : ⟪L u, L u⟫_ℂ = ⟪u, u⟫_ℂ := by
      simp only [L, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_mulVec]
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, dotProduct_comm]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun u hu => by
    simpa [hu] using (hnorm u).symm
  have hfin : ∀ W : Submodule ℂ (EuclideanSpace ℂ m), Module.finrank ℂ (W.map L) = Module.finrank ℂ W :=
    fun W => (Submodule.equivMapOfInjective L hinj W).finrank_eq.symm
  have hk := k.isLt
  constructor
  · obtain ⟨_, ⟨u, huW, rfl⟩, hv, hne⟩ := exists_mem_inf (W₁ := (eigSpan hB (Finset.Ici k)).map L)
      (W₂ := eigSpan hA (Finset.Iic i)) (by
        rw [hfin, finrank_eigSpan, finrank_eigSpan, Fin.card_Ici, Fin.card_Iic]
        omega)
    have h1 := le_re_inner hA i hv
    rw [hinner, hnorm] at h1
    exact le_of_mul_le_mul_right (h1.trans (re_inner_le hB k huW))
      (hnorm u ▸ sq_pos_of_pos (norm_pos_iff.mpr hne))
  · obtain ⟨_, ⟨u, huW, rfl⟩, hv, hne⟩ := exists_mem_inf (W₁ := (eigSpan hB (Finset.Iic k)).map L)
      (W₂ := eigSpan hA (Finset.Ici i')) (by
        rw [hfin, finrank_eigSpan, finrank_eigSpan, Fin.card_Iic, Fin.card_Ici]
        omega)
    have h1 := re_inner_le hA i' hv
    rw [hinner, hnorm] at h1
    exact le_of_mul_le_mul_right ((le_re_inner hB k huW).trans h1)
      (hnorm u ▸ sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- Interlacing for an isometric compression, in terms of `eigDesc`. -/
private lemma eigDesc_interlacing (hA : A.IsHermitian) {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ Fintype.card m) :
    eigDesc A (j + (Fintype.card n - Fintype.card m)) ≤ eigDesc (Vᴴ * A * V) j ∧
      eigDesc (Vᴴ * A * V) j ≤ eigDesc A j := by
  have hmn : Fintype.card m ≤ Fintype.card n := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective (f := V.mulVecLin) <|
        Function.LeftInverse.injective (g := Vᴴ.mulVecLin) fun u => by simp [Matrix.mulVec_mulVec, hV]
  have hB := isHermitian_conjTranspose_mul_mul V hA
  unfold eigDesc
  rw [dite_eq_left ⟨hA, by omega, by omega⟩, dite_eq_left ⟨hB, h1, h2⟩, dite_eq_left ⟨hA, h1, h2.trans hmn⟩]
  exact interlacing hA hV hB _ hmn _ (by dsimp only; omega) _ rfl

/-- **Cauchy interlacing** for isometric compressions and principal submatrices. -/
theorem proof : QD.CauchyInterlacing.Stmt := by
  intro ι κ _ _ _ _ A hA
  refine ⟨fun U hU j h1 h2 => eigDesc_interlacing hA hU j h1 h2, fun I j h1 h2 => ?_⟩
  let V : Matrix ι I ℂ := (1 : Matrix ι ι ℂ).submatrix id Subtype.val
  have hV : Vᴴ * V = 1 := Matrix.ext fun a b => by
    simp [V, Matrix.mul_apply, Matrix.one_apply, Subtype.val_injective.eq_iff]
  have hsub : Vᴴ * A * V = compress A I := Matrix.ext fun a b => by
    simp [V, compress, rectBlock, Matrix.mul_apply, Matrix.one_apply]
  have h := eigDesc_interlacing hA hV j h1 (by rwa [Fintype.card_coe])
  rwa [hsub, Fintype.card_coe] at h

end QD.CauchyInterlacing
