module

public import QD.Proofs.M6Pole.Deriv
public import QD.Proofs.M6Pole.Scalar

/-!
# Lemma 10.10, Step 1: the first derivative of the level

`DF(Q)V = ∑ r_j³ (L̂)_jj / ∑ r_j³` is a convex combination of diagonal entries of `L̂ = U^* 𝒟(V) U`, so

* `level_first_le`: `DF(Q)V ≤ ‖𝒟(V)‖` (the drift term `‖𝒲^dil‖` of (10.38));
* `level_first_self`: `F Q - C_op/16 ≤ DF(Q)Q`. In the direction of `Q` itself, `(L̂)_jj = μ_j = λ - r_j⁻¹`, so
  `DF(Q)Q = λ - ∑ r_j² / ∑ r_j³ ≥ λ - a` by the power mean inequality (the term `-(∂_s log p)(λ - a)` of (10.38)).
-/

@[expose] public section

open Matrix QD.Lib
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}
variable (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B))
include hM hF

theorem level_first_le (hFd : Differentiable ℝ F) (Q V : Matrix (Fin M) (Fin M) ℂ) :
    fderiv ℝ F Q V ≤ ‖dilation V‖ := by
  have : Nonempty (Fin M ⊕ Fin M) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h := level_first hM hF hFd Q V
  have hw := wt_pos hF Q
  have hS : 0 < ∑ j, wt F Q j ^ 3 := Finset.sum_pos (fun j _ => pow_pos (hw j) 3) Finset.univ_nonempty
  have hx : ∀ j, (hat (bU Q) (dilation V) j j).re ≤ ‖dilation V‖ := fun j =>
    (Complex.re_le_norm _).trans ((Walk.norm_entry_le_norm _ j j).trans
      (norm_hat_le (evU_star_mul _) (evU_mul_star _) _))
  have h2 : fderiv ℝ F Q V * ∑ j, wt F Q j ^ 3 ≤ ‖dilation V‖ * ∑ j, wt F Q j ^ 3 := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm ‖dilation V‖]
    exact mul_le_mul_of_nonneg_left (hx j) (pow_nonneg (hw j).le 3)
  exact le_of_mul_le_mul_right h2 hS

theorem level_first_self (hFd : Differentiable ℝ F) (hCop : 16 < Cop) (Q : Matrix (Fin M) (Fin M) ℂ) :
    F Q - Cop / 16 ≤ fderiv ℝ F Q Q := by
  have : Nonempty (Fin M ⊕ Fin M) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h := level_first hM hF hFd Q Q
  have hw := wt_pos hF Q
  set w := wt F Q with hwdef
  have hS : 0 < ∑ j, w j ^ 3 := Finset.sum_pos (fun j _ => pow_pos (hw j) 3) Finset.univ_nonempty
  have ha : 0 < Cop / 16 := by linarith
  have hdiag : ∀ j, (hat (bU Q) (dilation Q) j j).re = F Q - (w j)⁻¹ := by
    intro j
    rw [hat_self, dg, Matrix.diagonal_apply_eq, Complex.ofReal_re, hwdef, wt, inv_inv]
    ring
  have hsum : ∑ j, w j ^ 3 * (hat (bU Q) (dilation Q) j j).re = F Q * ∑ j, w j ^ 3 - ∑ j, w j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdiag]
    have := (hw j).ne'
    field_simp
  have hcard : (Fintype.card (Fin M ⊕ Fin M) : ℝ) = 2 * M := by
    rw [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hsq : ∑ j, w j ^ 2 = (Fintype.card (Fin M ⊕ Fin M) : ℝ) / (Cop / 16) ^ 2 := by
    rw [hwdef, level_sum_sq hM hF Q, hcard]
    ring
  have hpm := power_mean (fun j => (hw j).le) ha hsq
  rw [hcard] at hpm hsq
  -- `∑ r² ≤ a ∑ r³`
  have hle : ∑ j, w j ^ 2 ≤ Cop / 16 * ∑ j, w j ^ 3 := by
    rw [hsq]
    calc 2 * (M : ℝ) / (Cop / 16) ^ 2 = Cop / 16 * (2 * M / (Cop / 16) ^ 3) := by field_simp
      _ ≤ Cop / 16 * ∑ j, w j ^ 3 := mul_le_mul_of_nonneg_left hpm ha.le
  have h2 : (F Q - Cop / 16) * ∑ j, w j ^ 3 ≤ fderiv ℝ F Q Q * ∑ j, w j ^ 3 := by
    rw [h, hsum]
    linarith
  exact le_of_mul_le_mul_right h2 hS

end QD.M6Pole
