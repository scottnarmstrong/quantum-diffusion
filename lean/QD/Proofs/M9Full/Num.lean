module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 14.20: the numerical facts

`deg_facts`: the polynomial degree `m = ⌈K log J⌉ + 1` of the reference inverses: `e^{-c'm} ≤ J^{-2}` and
`(1 + b)^m ≤ (1 + b)²J^{K log(1+b)}`.
-/

@[expose] public section

open Filter

namespace QD.M9Full

/-- The degree `m = ⌈K log J⌉ + 1`. -/
noncomputable def degOf (K J : ℝ) : ℕ := ⌈K * Real.log J⌉₊ + 1

lemma deg_facts {K c' b J : ℝ} (hK : 0 ≤ K) (hKc : 2 ≤ K * c') (hb : 0 ≤ b) (hJ : 1 ≤ J) :
    1 ≤ degOf K J ∧ (degOf K J : ℝ) ≤ K * Real.log J + 2 ∧ Real.exp (-(c' * degOf K J)) ≤ J ^ (-2 : ℝ) ∧
      (1 + b) ^ degOf K J ≤ (1 + b) ^ 2 * J ^ (K * Real.log (1 + b)) := by
  have hJ0 : 0 < J := by linarith
  have hl : 0 ≤ Real.log J := Real.log_nonneg hJ
  have hKl : 0 ≤ K * Real.log J := mul_nonneg hK hl
  have hc1 : K * Real.log J ≤ (⌈K * Real.log J⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈K * Real.log J⌉₊ : ℝ) < K * Real.log J + 1 := Nat.ceil_lt_add_one hKl
  have hd : (degOf K J : ℝ) = ⌈K * Real.log J⌉₊ + 1 := by unfold degOf; push_cast; ring
  refine ⟨by unfold degOf; omega, by rw [hd]; linarith, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hJ0, Real.exp_le_exp, hd]
    have : 2 * Real.log J ≤ c' * (K * Real.log J) := by nlinarith
    nlinarith
  · have hb1 : 1 ≤ 1 + b := by linarith
    have hb0 : 0 < 1 + b := by linarith
    rw [← Real.rpow_natCast, hd]
    calc (1 + b) ^ ((⌈K * Real.log J⌉₊ : ℝ) + 1) ≤ (1 + b) ^ (K * Real.log J + 2) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      _ = (1 + b) ^ 2 * J ^ (K * Real.log (1 + b)) := by
          rw [Real.rpow_add hb0, Real.rpow_two, mul_comm]
          congr 1
          rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hJ0]
          congr 1; ring

end QD.M9Full
