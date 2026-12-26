module

public import QD.Statements.M3.M3HdruleClaim

/-!
# Proof of the claim `M3HdruleClaim`

§7.2. For the continuation the denominators are powers of `h_d`, and `h_d ≥ h` since the maximum is at
least the family constant. With jumps, the extra factors of (7.16) are trivial up to the order `q_*`.
-/

public section

namespace QD.M3HdruleClaim

theorem proof : QD.M3HdruleClaim.Stmt := by
  refine ⟨?_, ?_⟩
  · intro J η s C' _ _ _ _ hpos hC a _ h γ
    have h0 : 0 ≤ h := Real.rpow_nonneg hpos.le _
    refine ⟨?_, fun j => ?_⟩
    · simp only [γ, M3.familyDenominators, M3.familyLength, pow_one]
      exact le_mul_of_one_le_right h0 (le_trans hC (le_max_left _ _))
    · simp only [γ, M3.familyDenominators, pow_one]
  · intro L η s qstar hL hη hs hq h ht γ
    have hτ : 0 < 1 - s := by linarith
    have ht0 : 0 ≤ ht := Real.rpow_nonneg (by linarith) _
    have hL0 : 0 ≤ L := by linarith
    have hγ : ∀ j ≤ qstar, γ j = ht ^ j * L ^ (2 / 10 ^ 8 * (j : ℝ)) := by
      intro j hj
      simp only [γ, M3.jumpDenominators, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, mul_zero, add_zero,
        ite_eq_right (not_lt.mpr hj), pow_zero, mul_one]
    have hγ1 : γ 1 = ht * L ^ (2 / 10 ^ 8 : ℝ) := by
      rw [hγ 1 hq, pow_one, Nat.cast_one, mul_one]
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [hγ1]
      exact le_mul_of_one_le_right ht0 (Real.one_le_rpow (by linarith) (by positivity))
    · exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    · rw [hγ j hj, hγ1, mul_pow, Real.rpow_mul_natCast hL0]

end QD.M3HdruleClaim
