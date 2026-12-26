module

public import QD.Statements.M9.M9ProfilefactorClaim

/-!
# Proof of claim `M9ProfilefactorClaim` (comparison of profile weights)

The lower order `q` only weakens the decay, and `1 + d/(b_q h) ≤ max(1, b'/b_q) (1 + d/(b' h))`.
-/

public section

namespace QD.M9ProfilefactorClaim

/-- The comparison of the two weights at a distance `d ≥ 0`. -/
private lemma weight_le {bq b' h q q₁ d : ℝ} (hbq : 0 < bq) (hb' : 0 < b') (hh : 0 < h) (hq : 0 ≤ q)
    (hqq : q ≤ q₁) (hd : 0 ≤ d) :
    (1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / (b' * h)) ^ (-(q₁ / 2)) ≤
      max 1 (b' / bq) ^ (q / 2) * ((1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / (bq * h)) ^ (-(q / 2))) := by
  set m := max 1 (b' / bq)
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have ha : 0 ≤ d / (b' * h) := div_nonneg hd (mul_pos hb' hh).le
  have hb : 0 ≤ d / (bq * h) := div_nonneg hd (mul_pos hbq hh).le
  have hle : 1 + d / (bq * h) ≤ m * (1 + d / (b' * h)) := by
    have heq : d / (bq * h) = b' / bq * (d / (b' * h)) := by
      field_simp
    have := mul_le_mul_of_nonneg_right (le_max_right 1 (b' / bq)) ha
    rw [mul_add, mul_one, heq]
    exact add_le_add hm this
  have key : (1 + d / (b' * h)) ^ (-(q₁ / 2)) ≤ m ^ (q / 2) * (1 + d / (bq * h)) ^ (-(q / 2)) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -(q₁ / 2) ≤ -(q / 2))).trans ?_
    have h1 : 0 < 1 + d / (b' * h) := by linarith
    have h2 : 0 < 1 + d / (bq * h) := by linarith
    have hpow := Real.rpow_le_rpow h2.le hle (by linarith : 0 ≤ q / 2)
    rw [Real.mul_rpow hm0.le h1.le] at hpow
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _), one_mul]
    exact hpow
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left key (Real.rpow_nonneg (by linarith) _)

theorem proof : QD.M9ProfilefactorClaim.Stmt := by
  refine ⟨fun bq b' h q q₁ d hbq hb' hh hq hqq hd => weight_le hbq hb' hh hq hqq hd, ?_⟩
  intro Cpr q q₁ h hC hq hqq hh x y
  have hratio : q₁ / q = Cpr * q₁ / (Cpr * q) := (mul_div_mul_left q₁ q hC.ne').symm
  rw [hratio]
  exact weight_le (mul_pos hC hq) (mul_pos hC (hq.trans_le hqq)) hh hq.le hqq (Nat.cast_nonneg _)

end QD.M9ProfilefactorClaim
