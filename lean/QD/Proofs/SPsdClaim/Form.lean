module

public import QD.Defs.Model.Conductance

/-!
# Positivity of lazy symmetric substochastic forms, and the rows of the walk on `ℤ³`

A symmetric kernel with nonnegative entries, row sums at most one and diagonal at least `1/2` has a nonnegative quadratic
form, since `2S - 1` is again nonnegative. The row of the conductances at a site of `ℤ³` sums to the total conductance, so
the rows of the walk matrix sum to one.
-/

public section

namespace QD.SPsdClaim

/-- A symmetric kernel with nonnegative entries, row sums at most one and diagonal at least `1/2` has a nonnegative
quadratic form on every finite set. -/
theorem quadForm_nonneg_of_lazy {α : Type*} [DecidableEq α] (F : Finset α) (S : α → α → ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y ∈ F, S x y ≤ 1)
    (hdiag : ∀ x, 1 / 2 ≤ S x x) (f : α → ℝ) :
    0 ≤ ∑ x ∈ F, ∑ y ∈ F, f x * S x y * f y := by
  set T : α → α → ℝ := fun x y => 2 * S x y - if x = y then 1 else 0 with hT
  have hTsymm : ∀ x y, T x y = T y x := fun x y => by simp only [hT, hsymm x y, eq_comm]
  have hTnn : ∀ x y, 0 ≤ T x y := by
    intro x y
    simp only [hT]
    split_ifs with h
    · subst h
      linarith [hdiag x]
    · linarith [hnn x y]
  have h0 : 0 ≤ ∑ x ∈ F, ∑ y ∈ F, T x y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hTnn x y) (sq_nonneg _)
  have hexp : ∑ x ∈ F, ∑ y ∈ F, T x y * (f x + f y) ^ 2 =
      (∑ x ∈ F, ∑ y ∈ F, T x y * f x ^ 2) + (∑ x ∈ F, ∑ y ∈ F, T x y * f y ^ 2) +
        2 * ∑ x ∈ F, ∑ y ∈ F, T x y * (f x * f y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hswap : ∑ x ∈ F, ∑ y ∈ F, T x y * f y ^ 2 = ∑ x ∈ F, ∑ y ∈ F, T x y * f x ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hTsymm]
  have hsq : ∑ x ∈ F, ∑ y ∈ F, T x y * f x ^ 2 ≤ ∑ x ∈ F, f x ^ 2 := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_mul]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    simp only [hT, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx]
    linarith [hrow x]
  have hcross : ∑ x ∈ F, ∑ y ∈ F, T x y * (f x * f y) =
      2 * (∑ x ∈ F, ∑ y ∈ F, f x * S x y * f y) - ∑ x ∈ F, f x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h1 : ∀ y, T x y * (f x * f y) = 2 * (f x * S x y * f y) - if x = y then f x * f y else 0 := by
      intro y
      simp only [hT]
      split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx, sq]
  rw [hexp, hswap, hcross] at h0
  linarith

/-- The conductances of the bonds at a site `x` of `ℤ³` sum to the total conductance at `x`. -/
theorem hasSum_bond (c : Cond) (x : Site) : HasSum (fun y => c.bond x y) (c.degree x) := by
  unfold Cond.bond Cond.degree
  refine hasSum_sum fun j _ => HasSum.add (hasSum_ite_eq (x + coordVec j) (c x j)) ?_
  have h : (fun y => if x = y + coordVec j then c y j else 0) =
      fun y => if y = x - coordVec j then c (x - coordVec j) j else 0 := by
    funext y
    by_cases hy : y = x - coordVec j
    · simp [hy]
    · rw [ite_eq_right hy, ite_eq_right fun h : x = y + coordVec j => hy (eq_sub_of_add_eq h.symm)]
  rw [h]
  exact hasSum_ite_eq _ _

/-- The rows of the walk matrix `S` on `ℤ³` sum to one. -/
theorem hasSum_walk (c : Cond) (x : Site) : HasSum (fun y => walk c x y) 1 := by
  have hxx : c.bond x x = 0 := by
    have hne : ∀ j : Fin 3, x ≠ x + coordVec j := fun j h => by
      simpa [coordVec] using congrFun h j
    exact Finset.sum_eq_zero fun j _ => by simp [hne j]
  have h : (fun y => walk c x y) = fun y => c.bond x y + if y = x then 1 - c.degree x else 0 := by
    funext y
    unfold walk
    by_cases hy : y = x
    · subst hy
      simp [hxx]
    · simp [hy, Ne.symm hy]
  rw [h]
  have := (hasSum_bond c x).add (hasSum_ite_eq x (1 - c.degree x))
  rwa [add_sub_cancel] at this

end QD.SPsdClaim
