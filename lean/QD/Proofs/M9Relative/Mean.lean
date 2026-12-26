module

public import QD.Lib.Schur
public import QD.Lib.SupDist
public import QD.Lib.Walk
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Matrices

/-!
# The finite range part of the mean

proof of Lemma 14.13: "For the mean remove entries outside the given range symmetrically and restore zero sums on the
diagonal. The change has norm at most `Cn^{-97}`".
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Relative

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A symmetric matrix with both sums zero and entries at most `η` beyond the distance `R` is, up to a matrix with both sums
zero and norm at most `2 |Λ| η`, a symmetric matrix of range `R` with both sums zero. -/
lemma exists_range_part (E : Matrix Λ Λ ℂ) (hz : HasZeroSums E) (hsym : Eᵀ = E) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hfar : ∀ x y : Λ, R < supDist x.1 y.1 → ‖E x y‖ ≤ η) :
    ∃ Z : Matrix Λ Λ ℂ, SiteHasRange R Z ∧ Zᵀ = Z ∧ HasZeroSums Z ∧ HasZeroSums (E - Z) ∧
      ‖E - Z‖ ≤ 2 * Fintype.card Λ * η := by
  set F : Matrix Λ Λ ℂ := Matrix.of fun x y => if R < supDist x.1 y.1 then E x y else 0 with hF
  set D : Matrix Λ Λ ℂ := F - Matrix.diagonal fun x => ∑ y, F x y with hD
  have hFsym : Fᵀ = F := by
    ext x y
    have h1 : E y x = E x y := congrFun (congrFun hsym x) y
    simp only [hF, Matrix.transpose_apply, Matrix.of_apply, QD.Lib.SupDist.supDist_comm y.1 x.1, h1]
  have hDsym : Dᵀ = D := by
    rw [hD, Matrix.transpose_sub, hFsym, Matrix.diagonal_transpose]
  have hDrow : D *ᵥ (fun _ => (1 : ℂ)) = 0 := by
    funext x
    rw [hD, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, mul_one, Pi.zero_apply, sub_eq_zero]
    simp [Matrix.mulVec, dotProduct]
  have hDz : HasZeroSums D := by
    refine ⟨hDrow, ?_⟩
    rw [← Matrix.mulVec_transpose, hDsym, hDrow]
  have hsub : E - (E - D) = D := by abel
  refine ⟨E - D, fun x y hxy => ?_, ?_, ?_, ?_, ?_⟩
  · have hne : x ≠ y := by
      rintro rfl
      rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at hxy
      exact absurd hxy (not_lt.2 hR)
    simp [hD, hF, Matrix.diagonal_apply_ne _ hne, hxy]
  · rw [Matrix.transpose_sub, hsym, hDsym]
  · exact ⟨by rw [Matrix.sub_mulVec, hz.1, hDz.1, sub_zero], by rw [Matrix.vecMul_sub, hz.2, hDz.2, sub_zero]⟩
  · rw [hsub]
    exact hDz
  · rw [hsub]
    have hFle : ∀ x y, ‖F x y‖ ≤ η := by
      intro x y
      simp only [hF, Matrix.of_apply]
      split_ifs with h
      · exact hfar x y h
      · simpa using hη
    have hrow : ∀ x, ∑ y, ‖D x y‖ ≤ 2 * Fintype.card Λ * η := by
      intro x
      have h1 : ∑ y, ‖F x y‖ ≤ Fintype.card Λ * η := by
        refine (Finset.sum_le_sum fun y _ => hFle x y).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      have h2 : ∑ y, ‖Matrix.diagonal (fun x => ∑ y, F x y) x y‖ = ‖∑ y, F x y‖ := by
        rw [Finset.sum_eq_single x]
        · rw [Matrix.diagonal_apply_eq]
        · intro y _ hy
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hy), norm_zero]
        · exact fun h => absurd (Finset.mem_univ x) h
      have h3 : ∑ y, ‖D x y‖ ≤ ∑ y, ‖F x y‖ + ∑ y, ‖Matrix.diagonal (fun x => ∑ y, F x y) x y‖ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun y _ => by
          rw [hD, Matrix.sub_apply]
          exact norm_sub_le _ _
      rw [h2] at h3
      linarith only [h3, h1, norm_sum_le Finset.univ (fun y => F x y)]
    refine QD.Lib.Schur.norm_le_of_row_col_sum D (by positivity) hrow fun y => ?_
    have h1 : ∀ x, D x y = D y x := fun x => congrFun (congrFun hDsym y) x
    simp only [h1]
    exact hrow y

end QD.M9Relative
