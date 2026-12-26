module

public import QD.Defs.Setting.Inputs

/-!
# Library: the empirical tests of a box under pointwise bounds

A function at most `C` on every site has no excess above `C`, and a pointwise bound of `|g - m|` bounds its root mean square on
every box.
-/

@[expose] public section

namespace QD.Lib.BoxBounds

variable {Λ : Finset (Fin 3 → ℤ)}

lemma excessNorm_eq_zero (Q : Finset (Fin 3 → ℤ)) (C : ℝ) (f : Λ → ℝ) (h : ∀ x, f x ≤ C) : excessNorm Q C f = 0 := by
  have h0 : boxMean Q (fun x => max (f x - C) 0 ^ Numbers.excessExp) = 0 := by
    unfold boxMean
    rw [Finset.sum_eq_zero, zero_div]
    intro x _
    rw [max_eq_right (sub_nonpos.2 (h x)), zero_pow (by norm_num [Numbers.excessExp])]
  unfold excessNorm
  rw [h0, Real.zero_rpow (by norm_num [Numbers.excessExp])]

lemma rmsDeviation_le (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, ‖g x - m‖ ≤ a) :
    rmsDeviation Q g m ≤ a := by
  have h1 : boxMean Q (fun x => ‖g x - m‖ ^ 2) ≤ a ^ 2 := by
    unfold boxMean
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
    have hcard : (Finset.univ.filter fun x : Λ => x.1 ∈ Q).card ≤ Q.card :=
      Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => (Finset.mem_filter.1 hx).2)
        Subtype.val_injective.injOn
    refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sq_nonneg _)
  unfold rmsDeviation
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq ha)

end QD.Lib.BoxBounds
