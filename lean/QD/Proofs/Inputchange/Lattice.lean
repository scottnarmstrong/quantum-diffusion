module

public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import QD.Lib.Walk

/-!
# Proposition 12.3: balls of sites and exponential sums over a set of sites

At most `(2r+1)³` sites lie within `ℓ^∞` distance `r` of a site, so an exponentially decaying weight `e^{-κ|x-y|_∞}` sums over
any finite set of sites `Λ` to at most `(2r+1)³ + |Λ| e^{-κ r}` for every radius `r`. With `κ r` above `log |Λ|` the second term is
at most one; this is how the absolute row sums of the matrices of the proof stay polynomial in `J` although `|Λ|` is not.
-/

public section

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The sites of `Λ` within distance `r` of a point `x`. -/
lemma card_ball_le (x : Fin 3 → ℤ) (r : ℕ) :
    (Finset.univ.filter fun v : Λ => supDist x v.1 ≤ r).card ≤ (2 * r + 1) ^ 3 := by
  have h : (Finset.univ.filter fun v : Λ => supDist x v.1 ≤ r).card ≤
      (Finset.Icc (x - fun _ => (r : ℤ)) (x + fun _ => (r : ℤ))).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_) Subtype.val_injective.injOn
    have hv' : supDist x v.1 ≤ r := (Finset.mem_filter.mp hv).2
    have hi : ∀ i, (x i - v.1 i).natAbs ≤ r := fun i => (Finset.sup_le_iff.mp hv') i (Finset.mem_univ i)
    simp only [Finset.coe_Icc, Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply]
    exact ⟨fun i => by have := hi i; omega, fun i => by have := hi i; omega⟩
  refine h.trans_eq ?_
  rw [Pi.card_Icc]
  have h3 : ∀ i : Fin 3, (Finset.Icc ((x - fun _ => (r : ℤ) : Fin 3 → ℤ) i)
      ((x + fun _ => (r : ℤ) : Fin 3 → ℤ) i)).card = 2 * r + 1 := fun i => by
    rw [Int.card_Icc, Pi.sub_apply, Pi.add_apply]
    omega
  rw [Finset.prod_congr rfl fun i _ => h3 i]
  simp

/-- An exponential weight sums to at most `(2r+1)³ + |Λ| e^{-κ r}`. -/
lemma sum_exp_le (x : Fin 3 → ℤ) {κ : ℝ} (hκ : 0 ≤ κ) (r : ℕ) :
    ∑ v : Λ, Real.exp (-(κ * supDist x v.1)) ≤ ((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ * r)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun v : Λ => supDist x v.1 ≤ r]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans ?_
    · rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hκ (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast card_ball_le x r
  · refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(κ * r))) fun v hv => ?_).trans ?_
    · have hv' : r < supDist x v.1 := lt_of_not_ge (Finset.mem_filter.mp hv).2
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv'.le) hκ
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact_mod_cast (Finset.card_le_univ _)

end QD.Inputchange
