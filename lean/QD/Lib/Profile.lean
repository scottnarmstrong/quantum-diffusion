module

public import QD.Defs.M6.Profiles

/-!
# Library: the profile `p_h` is the square root of the squared profile `f_h` (§10.1)
-/

public section

namespace QD.Lib.Profile

/-- `p_h * p_h = f_h`, the profiles of order `q ≥ 40` at the length `h > 0`. -/
lemma profile_mul_self {Cpr q h : ℝ} (hC : 0 < Cpr) (hq : 40 ≤ q) (hh : 0 < h) (x y : Fin 3 → ℤ) :
    profile Cpr q h x y * profile Cpr q h x y = M6.sqProfile Cpr q h x y := by
  have hq0 : 0 < q := by linarith
  have h1 : (0 : ℝ) < 1 + (supDist x y : ℝ) := by positivity
  have h2 : (0 : ℝ) < 1 + (supDist x y : ℝ) / (Cpr * q * h) := by positivity
  unfold profile M6.sqProfile
  rw [mul_mul_mul_comm, ← Real.rpow_add h1, ← Real.rpow_add h2,
    show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, show -(q / 2) + -(q / 2) = -q by ring, Real.rpow_neg_one]

end QD.Lib.Profile
