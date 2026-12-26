module

public import QD.Defs.M6.Profiles
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 10.11: the profile with an additional power

"The second follows by summing the profile with the additional power" (proof of Lemma 10.11): the squared profile of
order `q` times
`(1 + |x - y|_∞)^ϑ` is at most `L^ϑ` times the squared profile of order `q - 1` with the same scale `L = C_pr q h`
(`sqProfile_mul_rpow_le`), so (10.5) at order `q - 1` bounds its sums by `C L^ϑ h²`. The weight changes by at most a
factor two along a step of the walk (`rpow_step_le`).
-/

@[expose] public section

namespace QD.M6Rows

/-- The squared profile with the additional power `(1 + d)^ϑ`, `0 ≤ ϑ ≤ 1`, against the order `q - 1`. -/
lemma sqProfile_mul_rpow_le {Cpr q h ϑ : ℝ} (hL : 1 ≤ Cpr * q * h) (hq : 1 < q) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (x y : Fin 3 → ℤ) :
    M6.sqProfile Cpr q h x y * (1 + (supDist x y : ℝ)) ^ ϑ ≤
      (Cpr * q * h) ^ ϑ * M6.sqProfile (Cpr * q / (q - 1)) (q - 1) h x y := by
  set L := Cpr * q * h with hLdef
  set d : ℝ := (supDist x y : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  have eL : Cpr * q / (q - 1) * (q - 1) * h = L := by
    rw [hLdef]
    field_simp [show q - 1 ≠ 0 by linarith]
  unfold M6.sqProfile
  rw [eL, ← hLdef, ← hd]
  set t : ℝ := 1 + d / L with ht
  have ht1 : 1 ≤ t := by
    have : 0 ≤ d / L := div_nonneg hd0 hL0.le
    linarith
  have ht0 : 0 < t := by linarith
  have h1 : (1 + d) ^ ϑ ≤ L ^ ϑ * t := by
    have e1 : 1 + d ≤ L * t := by
      rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hL0.ne']
      linarith
    calc (1 + d) ^ ϑ ≤ (L * t) ^ ϑ := Real.rpow_le_rpow (by linarith) e1 hϑ0
      _ = L ^ ϑ * t ^ ϑ := Real.mul_rpow hL0.le ht0.le
      _ ≤ L ^ ϑ * t := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL0.le _)
          calc t ^ ϑ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hϑ1
            _ = t := Real.rpow_one t
  have e2 : t ^ (-q) * t = t ^ (-(q - 1)) := by
    rw [show -(q - 1) = -q + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
  have hp : 0 ≤ (1 + d)⁻¹ * t ^ (-q) := mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg ht0.le _)
  calc (1 + d)⁻¹ * t ^ (-q) * (1 + d) ^ ϑ ≤ (1 + d)⁻¹ * t ^ (-q) * (L ^ ϑ * t) := mul_le_mul_of_nonneg_left h1 hp
    _ = L ^ ϑ * ((1 + d)⁻¹ * (t ^ (-q) * t)) := by ring
    _ = L ^ ϑ * ((1 + d)⁻¹ * t ^ (-(q - 1))) := by rw [e2]

/-- One step of the walk changes the weight `(1 + d)^ϑ` by at most a factor two. -/
lemma rpow_step_le {d d' ϑ : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (hstep : d' ≤ d + 1) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) :
    (1 + d') ^ ϑ ≤ 2 * (1 + d) ^ ϑ := by
  calc (1 + d') ^ ϑ ≤ (2 * (1 + d)) ^ ϑ := Real.rpow_le_rpow (by linarith) (by linarith) hϑ0
    _ = 2 ^ ϑ * (1 + d) ^ ϑ := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 2 * (1 + d) ^ ϑ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
        calc (2 : ℝ) ^ ϑ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hϑ1
          _ = 2 := Real.rpow_one 2

/-- The oscillation factor `min(1, ((1 + d)/h)^ϑ) ≤ (1 + d)^ϑ / h^ϑ`. -/
lemma min_rpow_le {d h ϑ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) :
    min 1 (((1 + d) / h) ^ ϑ) ≤ (1 + d) ^ ϑ / h ^ ϑ := by
  rw [← Real.div_rpow (by linarith) hh.le]
  exact min_le_right _ _

end QD.M6Rows
