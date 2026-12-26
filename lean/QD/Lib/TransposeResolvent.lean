module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Transforms
public import QD.Defs.M4.Setting
public import QD.Lib.Cplx
public import QD.Lib.SiteTrace

/-!
# Library: transposing the input of the shifted resolvent

"Conjugating the Hermitian input transposes the shifted resolvent at fixed upper parameter" and therefore transposes `X` and `𝓕`
(proof of Lemma 14.12). The lemmas on `twoRes`, `shiftedResolvent`, the positive branch and the transfer are moved
unchanged from the proof of Lemma 14.12; the originals stay until the final clean-up.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexConjugate

namespace QD.Lib.TransposeResolvent

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ}

lemma twoRes_transpose (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Aᵀ Bᵀ = (twoRes A B)ᵀ := by
  ext x y
  simp only [twoRes, transpose_apply]
  rw [Finset.sum_comm]

lemma shiftedResolvent_transpose (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) : shiftedResolvent Hᵀ S s z g = (shiftedResolvent H S s z g)ᵀ := by
  have e : shiftedArg Hᵀ S s z g = (shiftedArg H S s z g)ᵀ := by
    simp only [shiftedArg, transpose_sub, transpose_smul, transpose_one, orbDiag, diagonal_transpose]
  rw [shiftedResolvent, shiftedResolvent, e, transpose_nonsing_inv]

lemma twoRes_conj_transpose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Gᵀ (Gᵀ)ᴴ = (twoRes G Gᴴ)ᵀ := by
  have e : (Gᵀ)ᴴ = (Gᴴ)ᵀ := by
    ext i j
    rfl
  rw [e, twoRes_transpose]

lemma isPositiveBranch_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E : ℝ} {g : Λ → ℂ}
    (h : IsPositiveBranch H S s E g) : IsPositiveBranch Hᵀ S s E g := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨h1, ⟨?_, fun x => ?_⟩, h4, ?_⟩
  · have e : shiftedArg Hᵀ S s E g = (shiftedArg H S s E g)ᵀ := by
      simp only [shiftedArg, transpose_sub, transpose_smul, transpose_one, orbDiag, diagonal_transpose]
    rw [e]
    exact (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).1 h2)
  · rw [shiftedResolvent_transpose]
    exact h3 x
  · rw [shiftedResolvent_transpose, twoRes_transpose, ← QD.Lib.twoRes_swap]
    exact h5

/-- The transfer matrix of the transposed two-resolvent matrix is the transposed transfer matrix. -/
lemma transfer_transpose {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S)
    (τ : ℝ) (X : Matrix n n ℂ) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    IsUnit (1 + (τ : ℂ) • (Xᵀ * (1 - cplx S))) ∧ transfer S τ Xᵀ = (transfer S τ X)ᵀ := by
  set L : Matrix n n ℂ := 1 - cplx S with hL
  have hLt : Lᵀ = L := by rw [hL, transpose_sub, transpose_one, hS]
  set A := (τ : ℂ) • Xᵀ with hA
  have e1 : (1 + (τ : ℂ) • (X * L))ᵀ = 1 + L * A := by
    rw [transpose_add, transpose_one, transpose_smul, transpose_mul, hLt, hA, Matrix.mul_smul]
  have e2 : (τ : ℂ) • (Xᵀ * L) = A * L := by rw [hA, Matrix.smul_mul]
  have h1 : IsUnit (1 + L * A).det := by
    rw [← e1, det_transpose]
    exact (isUnit_iff_isUnit_det _).1 hN
  have h2 : IsUnit (1 + A * L).det := by rwa [det_one_add_mul_comm]
  refine ⟨by rw [e2]; exact (isUnit_iff_isUnit_det _).2 h2, ?_⟩
  have hpush : A * (1 + L * A)⁻¹ = (1 + A * L)⁻¹ * A := by
    have h : (1 + A * L) * A = A * (1 + L * A) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have h' : (1 + A * L)⁻¹ * ((1 + A * L) * A) * (1 + L * A)⁻¹ =
        (1 + A * L)⁻¹ * (A * (1 + L * A)) * (1 + L * A)⁻¹ := by rw [h]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ h2, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (1 + L * A),
      mul_nonsing_inv _ h1, Matrix.mul_one] at h'
    exact h'
  have e3 : ((τ : ℂ) • X)ᵀ = A := by rw [transpose_smul]
  rw [transfer, transfer, ← hL, e2, ← hA, transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv, e1, e3,
    hpush]

lemma solvesShifted_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : SolvesShifted H S s z g) : SolvesShifted Hᵀ S s z g := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x => ?_⟩
  · have e : shiftedArg Hᵀ S s z g = (shiftedArg H S s z g)ᵀ := by
      simp only [shiftedArg, transpose_sub, transpose_smul, transpose_one, orbDiag, diagonal_transpose]
    rw [e]
    exact (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).1 h1)
  · rw [shiftedResolvent_transpose]
    exact h2 x

lemma isUpperSolution_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : IsUpperSolution H S s z g) : IsUpperSolution Hᵀ S s z g :=
  ⟨h.1, solvesShifted_transpose h.2.1, h.2.2⟩

lemma isStabilityBranch_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S s z g) : M4.IsStabilityBranch Hᵀ S s z g :=
  h.imp isUpperSolution_transpose (And.imp_right isPositiveBranch_transpose)

end QD.Lib.TransposeResolvent
