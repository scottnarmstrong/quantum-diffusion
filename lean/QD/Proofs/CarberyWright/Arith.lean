module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential

/-!
# The closing arithmetic of the Carbery–Wright proof

`C₀ (r²)^{-1/4} (εX)^{1/2} e^{(εX - M)/(20r)} ≤ (200 C₀ + 10) ε^{1/2}` for `X = 2M + 140r`, `ε < 1/100`.
-/

@[expose] public section

open Real

namespace QD.CarberyWright

lemma closing_arith {C₀ r M ε : ℝ} (hC : 0 ≤ C₀) (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε) (hε1 : ε < 1 / 100) :
    C₀ * ((r ^ 2) ^ (-(1 / 4) : ℝ) * (ε * (2 * M + 140 * r)) ^ (1 / 2 : ℝ)) *
        Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r)) ≤ (200 * C₀ + 10) * ε ^ (1 / 2 : ℝ) := by
  set u := M / r with hu
  have hu0 : 0 ≤ u := by positivity
  have hX : 2 * M + 140 * r = r * (2 * u + 140) := by rw [hu]; field_simp
  have hpow : (r ^ 2) ^ (-(1 / 4) : ℝ) * (ε * (2 * M + 140 * r)) ^ (1 / 2 : ℝ) =
      ε ^ (1 / 2 : ℝ) * (2 * u + 140) ^ (1 / 2 : ℝ) := by
    rw [hX, show ε * (r * (2 * u + 140)) = ε * (2 * u + 140) * r by ring,
      Real.mul_rpow (by positivity) hr.le, Real.mul_rpow hε.le (by positivity)]
    rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
    have : r ^ (2 * (-(1 / 4)) : ℝ) * r ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    calc r ^ (2 * (-(1 / 4)) : ℝ) * (ε ^ (1 / 2 : ℝ) * (2 * u + 140) ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ))
        = (r ^ (2 * (-(1 / 4)) : ℝ) * r ^ (1 / 2 : ℝ)) * (ε ^ (1 / 2 : ℝ) * (2 * u + 140) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [this, one_mul]
  have hsq : (2 * u + 140) ^ (1 / 2 : ℝ) ≤ 2 * u + 140 :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have hexp1 : (ε * (2 * M + 140 * r) - M) / (20 * r) ≤ 7 / 100 - 49 / 1000 * u := by
    rw [div_le_iff₀ (by positivity), hu]
    have : ε * (2 * M + 140 * r) ≤ (2 * M + 140 * r) / 100 := by
      have h0 : 0 ≤ 2 * M + 140 * r := by positivity
      nlinarith
    field_simp
    nlinarith
  have hexp2 : Real.exp (7 / 100) ≤ 108 / 100 := by
    have := Real.exp_bound' (x := 7 / 100) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hexp3 : 2 * u + 140 ≤ 140 * Real.exp (49 / 1000 * u) := by
    have := Real.add_one_le_exp (49 / 1000 * u)
    nlinarith
  have hkey : (2 * u + 140) * Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r)) ≤ 152 := by
    calc (2 * u + 140) * Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r))
        ≤ (140 * Real.exp (49 / 1000 * u)) * Real.exp (7 / 100 - 49 / 1000 * u) := by
          gcongr
      _ = 140 * Real.exp (7 / 100) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 152 := by nlinarith
  rw [hpow]
  have he : 0 ≤ ε ^ (1 / 2 : ℝ) := by positivity
  calc C₀ * (ε ^ (1 / 2 : ℝ) * (2 * u + 140) ^ (1 / 2 : ℝ)) * Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r))
      ≤ C₀ * (ε ^ (1 / 2 : ℝ) * (2 * u + 140)) * Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r)) := by
        gcongr
    _ = C₀ * ε ^ (1 / 2 : ℝ) * ((2 * u + 140) * Real.exp ((ε * (2 * M + 140 * r) - M) / (20 * r))) := by ring
    _ ≤ C₀ * ε ^ (1 / 2 : ℝ) * 152 := by gcongr
    _ ≤ _ := by nlinarith

end QD.CarberyWright
