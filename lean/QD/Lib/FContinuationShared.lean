module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Shifted
public import QD.Defs.M4.Setting
public import QD.Lib.CellAverage
public import QD.Lib.PersistShared

/-!
# Library: four facts shared by Proposition 11.5 and proofs

Moved unchanged (`private` dropped) from `QD.Proofs.M2Derivatives` (`norm_cellAverage_mulVec_apply_le`),
`QD.Proofs.ContinuationLocal.Inverses` (`heightLength_sq_inv`), `QD.Proofs.M3Boxdrift.Stoch` (`isUnit_of_branch`) and
`QD.Proofs.Persist.Shared01Facts` (`nonempty_of_cube`); copies were in `QD.Proofs.FContinuation`.
-/

public section

open scoped Matrix

namespace QD.Lib.FContinuationShared

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The grid average does not increase the sup norm. -/
lemma norm_cellAverage_mulVec_apply_le (𝒢 : Finpartition Λ) {w : Λ → ℂ} {b : ℝ} (hw : ∀ y, ‖w y‖ ≤ b)
    (x : Λ) : ‖(cellAverage 𝒢 *ᵥ w) x‖ ≤ b := by
  rw [QD.Lib.cellAverage_eq_cplx 𝒢]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y, ‖cplx (QD.Lib.realAverage 𝒢) x y * w y‖ ≤ ∑ y, QD.Lib.realAverage 𝒢 x y * b := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h : cplx (QD.Lib.realAverage 𝒢) x y = (QD.Lib.realAverage 𝒢 x y : ℂ) := rfl
        rw [norm_mul, h, Complex.norm_real, Real.norm_of_nonneg (QD.Lib.realAverage_nonneg 𝒢 x y)]
        exact mul_le_mul_of_nonneg_left (hw y) (QD.Lib.realAverage_nonneg 𝒢 x y)
    _ = b := by rw [← Finset.sum_mul, QD.Lib.realAverage_row_sum, one_mul]

/-- `h^{-2} = τ + η` for `h = (τ + η)^{-1/2}`. -/
lemma heightLength_sq_inv {τ η : ℝ} (h : 0 < τ + η) : (heightLength τ η ^ 2)⁻¹ = τ + η := by
  unfold heightLength
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le, show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    inv_inv]

lemma isUnit_of_branch {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ}
    {s : ℝ} {z : ℂ} {g : Λ → ℂ} (h : M4.IsStabilityBranch H S s z g) : IsUnit (shiftedArg H S s z g) := by
  rcases h with h | ⟨hz, h⟩
  · exact h.2.1.1
  · have e : ((z.re : ℂ)) = z := Complex.ext (by simp) (by simp [hz])
    rw [← e]
    exact h.2.1.1

/-- A cube of side `n ≥ 1` has a site. -/
lemma nonempty_of_cube {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) (hn : 1 ≤ n) : Nonempty Λ := by
  have hc := QD.Lib.PersistShared.card_cube h
  have : 0 < Λ.card := by rw [hc]; positivity
  obtain ⟨x, hx⟩ := Finset.card_pos.1 this
  exact ⟨⟨x, hx⟩⟩

end QD.Lib.FContinuationShared
