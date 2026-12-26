module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Lemma 16.10: the final count

"Summing over the classes, the four fields and the cells proves (16.31), since `r ≤ J^{200B}` and `c_av < 1`": a power of
`J` times `exp(-κJ^a)` is bounded (`u^s ≤ ⌈s⌉! e^u`), so `256 r^{12} exp(-κJ^a) ≤ C_D r^{-D}` for `1 ≤ r ≤ J^{200B}`.
-/

@[expose] public section

namespace QD.M11Averages

open Real

/-- `u^s ≤ ⌈s⌉! e^u` for `u, s ≥ 0`. -/
lemma rpow_le_factorial_mul_exp {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) : u ^ s ≤ (⌈s⌉₊).factorial * exp u := by
  have hf : (1 : ℝ) ≤ (⌈s⌉₊).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
  rcases le_or_gt u 1 with h1 | h1
  · exact (rpow_le_one hu h1 hs).trans (one_le_mul_of_one_le_of_one_le hf (one_le_exp hu))
  · have h2 : u ^ s ≤ u ^ ((⌈s⌉₊ : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil s)
    rw [rpow_natCast] at h2
    have h3 := Real.pow_div_factorial_le_exp (x := u) hu ⌈s⌉₊
    rw [div_le_iff₀ (by positivity)] at h3
    linarith

/-- The constant `C_D`. -/
noncomputable def cTail (B D a κ : ℝ) : ℝ :=
  256 * (⌈200 * B * (12 + D) / a⌉₊).factorial / κ ^ (200 * B * (12 + D) / a)

/-- **The final count.** -/
lemma tail_bound {r J B D a κ : ℝ} (hJ : 1 ≤ J) (hr : 1 ≤ r) (hrB : r ≤ J ^ (200 * B)) (hB : 0 ≤ B) (hD : 0 < D)
    (ha : 0 < a) (hκ : 0 < κ) : 256 * r ^ 12 * exp (-(κ * J ^ a)) ≤ cTail B D a κ * r ^ (-D) := by
  set N := 200 * B * (12 + D) with hN
  set s := N / a with hs
  set n := ⌈s⌉₊
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := by linarith
  have hN0 : 0 ≤ N := by positivity
  have hs0 : 0 ≤ s := div_nonneg hN0 ha.le
  set u := κ * J ^ a with hu
  have hu0 : 0 ≤ u := by positivity
  have hκs : 0 < κ ^ s := rpow_pos_of_pos hκ s
  have hJN : J ^ N = u ^ s / κ ^ s := by
    have e1 : N = a * s := by rw [hs]; field_simp
    rw [e1, rpow_mul hJ0.le, hu, mul_rpow hκ.le (rpow_nonneg hJ0.le a)]
    field_simp
  have h1 : J ^ N * exp (-u) ≤ (n.factorial : ℝ) / κ ^ s := by
    rw [hJN, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hκs]
    have h := mul_le_mul_of_nonneg_right (rpow_le_factorial_mul_exp hu0 hs0) (exp_pos (-u)).le
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h
    exact h
  have h2 : r ^ (12 + D) ≤ J ^ N := by
    calc r ^ (12 + D) ≤ (J ^ (200 * B)) ^ (12 + D) := rpow_le_rpow hr0.le hrB (by linarith)
      _ = J ^ N := by rw [← rpow_mul hJ0.le]
  have e2 : r ^ 12 = r ^ (12 + D) * r ^ (-D) := by
    rw [← rpow_add hr0, add_neg_cancel_right]
    norm_cast
  have hrD : 0 ≤ r ^ (-D) := (rpow_pos_of_pos hr0 _).le
  have hex : 0 ≤ exp (-u) := (exp_pos _).le
  calc 256 * r ^ 12 * exp (-u) = 256 * (r ^ (12 + D) * exp (-u)) * r ^ (-D) := by rw [e2]; ring
    _ ≤ 256 * (J ^ N * exp (-u)) * r ^ (-D) := by gcongr
    _ ≤ 256 * ((n.factorial : ℝ) / κ ^ s) * r ^ (-D) := by gcongr
    _ = cTail B D a κ * r ^ (-D) := by rw [cTail]; ring

/-- `√(s² + x²) ≤ s + x`. -/
lemma sqrt_sq_add_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) : √(s ^ 2 + x ^ 2) ≤ s + x := by
  rw [← sqrt_sq (add_nonneg hs hx)]
  exact sqrt_le_sqrt (by nlinarith)

end QD.M11Averages
