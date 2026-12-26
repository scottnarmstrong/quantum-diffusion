module

public import QD.Defs.M1.Shifted
public import QD.Defs.Setting.Lengths
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proposition 11.1: the inequalities in `J` for large `J`

The block change `5 J^{0.00003} h^{-1/2}` of the summed bound (a) is at most
`J^{0.00004} h^{-1/2}`, hence at most `J^{-1/4}` since `h ≥ h(s_J) ≥ J/2`; and the sum of the conditional failure bounds
`C n³ exp(-cMJ²R⁴)` (path norms, Lemma 11.2, at most two parameters) and `exp(-J^{0.00004})` (Proposition 11.5,
Proposition 8.11 at each upper parameter) is at most `exp(-J^{0.00003})`
("`Cn³exp(-cMJ²R⁴) + 3exp(-J^{0.00004}) ≤ exp(-J^{0.00003})`").
-/

@[expose] public section

namespace QD.Propagation

/-- `J^{a} = (J^{0.00001})^{k}` for `a = k · 0.00001`. -/
lemma rpow_eq_pow_small {J : ℝ} (hJ : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) * (0.00001 : ℝ)) = (J ^ (0.00001 : ℝ)) ^ k := by
  rw [mul_comm, Real.rpow_mul hJ, Real.rpow_natCast]

/-- For `J ≥ 8^{100000}`, `J^{0.00001} ≥ 8`. -/
lemma eight_le_rpow_small {J : ℝ} (hJ : (8 : ℝ) ^ (100000 : ℕ) ≤ J) : 8 ≤ J ^ (0.00001 : ℝ) := by
  have h2 : (0 : ℝ) ≤ (8 : ℝ) ^ (100000 : ℕ) := by positivity
  have := Real.rpow_le_rpow h2 hJ (by norm_num : (0 : ℝ) ≤ 0.00001)
  refine le_trans (le_of_eq ?_) this
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `5 J^{0.00003} ≤ J^{0.00004}` for `J ≥ 8^{100000}` (then `J^{0.00001} ≥ 8`). -/
lemma five_mul_le {J : ℝ} (hJ : (8 : ℝ) ^ (100000 : ℕ) ≤ J) : 5 * J ^ (0.00003 : ℝ) ≤ J ^ (0.00004 : ℝ) := by
  have hJ0 : 0 ≤ J := le_trans (by positivity) hJ
  have hu := eight_le_rpow_small hJ
  have e3 : J ^ (0.00003 : ℝ) = (J ^ (0.00001 : ℝ)) ^ 3 := by
    rw [← rpow_eq_pow_small hJ0]
    norm_num
  have e4 : J ^ (0.00004 : ℝ) = (J ^ (0.00001 : ℝ)) ^ 4 := by
    rw [← rpow_eq_pow_small hJ0]
    norm_num
  rw [e3, e4]
  set u := J ^ (0.00001 : ℝ)
  have : 0 ≤ u ^ 3 := by positivity
  nlinarith

/-- `h(s_J) ≥ J/2` for `J ≥ 1` and `0 ≤ η ≤ J^{-2}`. -/
lemma half_le_heightLength_timeOf {J η : ℝ} (hJ : 1 ≤ J) (hη0 : 0 ≤ η) (hη : η ≤ J ^ (-2 : ℝ)) :
    J / 2 ≤ heightLength (1 - timeOf J) η := by
  unfold heightLength timeOf
  have hJ0 : 0 < J := by linarith
  have hj : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have e : 1 - (1 - J ^ (-2 : ℝ)) + η = J ^ (-2 : ℝ) + η := by ring
  rw [e]
  have hle : J ^ (-2 : ℝ) + η ≤ 4 * J ^ (-2 : ℝ) := by linarith
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  refine le_trans (le_of_eq ?_) h1
  rw [Real.mul_rpow (by norm_num) hj.le, ← Real.rpow_mul hJ0.le,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num
  ring

/-- `J^{0.00004} h^{-1/2} ≤ J^{-1/4}` for `h ≥ J/2` and `J ≥ 16`. -/
lemma rpow_mul_le_quarter {J h : ℝ} (hJ : 16 ≤ J) (hh : J / 2 ≤ h) :
    J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) ≤ J ^ (-(1 / 4 : ℝ)) := by
  have hJ0 : 0 < J := by linarith
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  rw [Real.div_rpow hJ0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2), div_inv_eq_mul] at h1
  -- `2^{1/2} ≤ J^{0.24996}`
  have hsq : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ J ^ (0.24996 : ℝ) := by
    have a1 : (2 : ℝ) ^ (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 8 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [a1]
    calc (16 : ℝ) ^ (1 / 8 : ℝ) ≤ (16 : ℝ) ^ (0.24996 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ J ^ (0.24996 : ℝ) := Real.rpow_le_rpow (by norm_num) hJ (by norm_num)
  have hA : 0 ≤ J ^ (0.00004 : ℝ) := (Real.rpow_pos_of_pos hJ0 _).le
  calc J ^ (0.00004 : ℝ) * h ^ (-(1 / 2 : ℝ)) ≤ J ^ (0.00004 : ℝ) * (J ^ (-(1 / 2 : ℝ)) * 2 ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hA
    _ ≤ J ^ (0.00004 : ℝ) * (J ^ (-(1 / 2 : ℝ)) * J ^ (0.24996 : ℝ)) := by
        gcongr
    _ = J ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
        norm_num

end QD.Propagation
