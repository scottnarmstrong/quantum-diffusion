module

public import QD.Defs.Setting.Inputs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Library: sums of a walk over a set, and sums of excess powers
-/

public section

namespace QD.Lib.SumExcess

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The sum over a set of `S f` is at most the sum of `f` over a set containing the neighbours. -/
lemma sum_walk_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsym : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (F F' : Finset Λ) (hF : ∀ x ∈ F, ∀ y, S x y ≠ 0 → y ∈ F') (f : Λ → ℝ)
    (hf : ∀ y, 0 ≤ f y) : ∑ x ∈ F, ∑ y, S x y * f y ≤ ∑ y ∈ F', f y := by
  have h1 : ∑ x ∈ F, ∑ y, S x y * f y = ∑ x ∈ F, ∑ y ∈ F', S x y * f y := by
    refine Finset.sum_congr rfl fun x hx => (Finset.sum_subset (Finset.subset_univ F') fun y _ hy => ?_).symm
    rw [not_imp_comm.1 (hF x hx y) hy, zero_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (hf y) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun x _ _ => hS0 x y).trans ?_
  simp_rw [hsym _ y]
  exact (hrow y).le

/-- An excess norm bound as a bound on the sum of the powers. -/
lemma sum_excess_le {Q : Finset (Fin 3 → ℤ)} (hQ : 0 < Q.card) {C μ : ℝ} {f : Λ → ℝ} (h : excessNorm Q C f ≤ μ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), max (f x - C) 0 ^ Numbers.excessExp ≤
      Q.card * μ ^ Numbers.excessExp := by
  have hk : Numbers.excessExp ≠ 0 := by
    unfold Numbers.excessExp
    exact Nat.succ_ne_zero _
  unfold excessNorm boxMean at h
  set T := ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), max (f x - C) 0 ^ Numbers.excessExp with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_right _ _) _
  have hQr : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ
  have h0 : 0 ≤ T / Q.card := div_nonneg hT0 hQr.le
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h Numbers.excessExp
  rw [one_div, Real.rpow_inv_natCast_pow h0 hk, div_le_iff₀ hQr] at h1
  linarith

end QD.Lib.SumExcess
