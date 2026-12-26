module

public import QD.Statements.Exist.ExistLevel
import QD.Lib.BulkInterval

/-!
# Proof of `ExistLevel` (Definition 18.1)

With `m = M^{0.9} > 0` one has `J_j = exp(m B^j)`, so `J_j^{200} ≤ r < J_j^{200B}` says that `B^j ≤ log r / (200 m) < B^{j+1}`.
The hypothesis `r ≥ J_0^{200}` says that this quotient is at least one, and exactly one power window of `B > 1` contains it.
-/

public section

namespace QD.ExistLevel

/-- The window of level `j`, read on the logarithmic scale. -/
private lemma isLevelOf_iff {M : ℕ} {B r : ℝ} (hM : 1 ≤ M) (hr : 0 < r) (j : ℕ) :
    IsLevelOf M B r j ↔
      B ^ j ≤ Real.log r / ((M : ℝ) ^ Numbers.lengthExp * 200) ∧
        Real.log r / ((M : ℝ) ^ Numbers.lengthExp * 200) < B ^ (j + 1) := by
  have hm : 0 < (M : ℝ) ^ Numbers.lengthExp := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
  have h200 : 0 < (M : ℝ) ^ Numbers.lengthExp * 200 := mul_pos hm (by norm_num)
  unfold IsLevelOf
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, ← Real.exp_mul, ← Real.le_log_iff_exp_le hr,
    ← Real.log_lt_iff_lt_exp hr, le_div_iff₀ h200, div_lt_iff₀ h200]
  have hlow : B ^ j * ((M : ℝ) ^ Numbers.lengthExp * 200) = (M : ℝ) ^ Numbers.lengthExp * B ^ j * 200 := by ring
  have hupp : B ^ (j + 1) * ((M : ℝ) ^ Numbers.lengthExp * 200) =
      (M : ℝ) ^ Numbers.lengthExp * B ^ j * (200 * B) := by ring
  rw [hlow, hupp]

/-- **`ExistLevel`**: for `r ≥ J_0^{200}` there is exactly one level of `r`. -/
theorem proof : Stmt := by
  intro M B hM hB r hr
  have hr0 : 0 < r := by
    refine (Real.rpow_pos_of_pos ?_ _).trans_le hr
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact Real.exp_pos _
  have hm : 0 < (M : ℝ) ^ Numbers.lengthExp := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
  have hx : 1 ≤ Real.log r / ((M : ℝ) ^ Numbers.lengthExp * 200) := by
    rw [one_le_div (mul_pos hm (by norm_num)), Real.le_log_iff_exp_le hr0, Real.exp_mul]
    rwa [QD.Lib.BulkInterval.lengthJ_eq_exp, pow_zero, mul_one] at hr
  obtain ⟨j, hj⟩ := exists_nat_pow_near hx hB
  refine ⟨j, (isLevelOf_iff hM hr0 j).2 hj, fun k hk => ?_⟩
  have hk' := (isLevelOf_iff hM hr0 k).1 hk
  have hkj : k < j + 1 := (pow_lt_pow_iff_right₀ hB).1 (hk'.1.trans_lt hj.2)
  have hjk : j < k + 1 := (pow_lt_pow_iff_right₀ hB).1 (hj.1.trans_lt hk'.2)
  omega

end QD.ExistLevel
