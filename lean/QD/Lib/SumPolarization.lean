module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Library: the average of a bounded family, and polarization in the second argument

Two elementary general facts. `inv_card_mul_sum_le` is the general form of `QD.M9Energy.inv_mul_sum_fin_le`;
`inner_apply_right_polarization` is the general form of `UnboundedSpectral.StoneFormula.inner_apply_right_polarization`
(a library module, so that proofs need not import proof modules).
-/

public section

open scoped InnerProductSpace

namespace QD.Lib.SumPolarization

/-- The average over a finite type of a family bounded by `C ≥ 0` is at most `C`. -/
lemma inv_card_mul_sum_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, f i ≤ C) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ≤ C := by
  have h1 : ∑ i, f i ≤ Fintype.card ι * C := (Finset.sum_le_sum fun i _ => h i).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hC (inv_mul_le_one (a := (Fintype.card ι : ℝ)))

/-- Polarization of `⟪x, T y⟫` into the quadratic form of a linear map `T` of a complex inner product space. -/
lemma inner_apply_right_polarization {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [FunLike F E E]
    [LinearMapClass F ℂ E E] (T : F) (x y : E) :
    ⟪x, T y⟫_ℂ = (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ -
      Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ +
      Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

end QD.Lib.SumPolarization
