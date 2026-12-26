module

public import QD.Defs.Setting.Inputs

/-!
# Library: upper bounds of the profile `p_J` (§3.1)

The profile is at most its decaying factor, and at most one.
-/

public section

namespace QD.Lib.ProfileBounds

lemma profile_le {Cpr q J : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) (x y : Fin 3 → ℤ) :
    profile Cpr q J x y ≤ (1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ (-(q / 2)) := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  unfold profile
  refine mul_le_of_le_one_left (Real.rpow_nonneg ?_ _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have : 0 ≤ (supDist x y : ℝ) / (Cpr * q * J) := div_nonneg hd (mul_nonneg (mul_nonneg hC hq) hJ)
  linarith

lemma profile_le_one {Cpr q J : ℝ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) (x y : Fin 3 → ℤ) :
    profile Cpr q J x y ≤ 1 := by
  refine (profile_le hC hq hJ x y).trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
  exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hC hq) hJ))

end QD.Lib.ProfileBounds
