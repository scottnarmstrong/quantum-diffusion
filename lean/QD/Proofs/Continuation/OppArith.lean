module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.ENNReal.Real

/-!
# Arithmetic of the constants for opposite signs (proof of Proposition 5.9)

`(|Δ| + τ')‖[𝒴]‖` and `‖[C_{τ'}]‖_{τ'}` are bounded by `20B⁴` and `24B⁴` times the initial distance.
-/

@[expose] public section

namespace QD.Continuation

/-- The bound on `(|Δ| + τ')‖[𝒴]‖`, using `(|Δ| + τ')‖Υ⁻¹‖ = |Δ| + τ` and `(|Δ| + τ)‖X‖ ≤ B`. -/
lemma arith_Y {t t' r q Cs x d1 d2 d3 Xd Bc N : ℝ} (hrr : t' * r = t) (ht' : 0 ≤ t')
    (hN : N ≤ q * d1 * (Cs * r) * 2 * x + 2 * (Cs ^ 2 * r * (4 * (q * d1) + d3)) * 2 * x +
      2 * (Cs * r) * (q * d1) * x + 2 * (Cs * r) * 2 * Xd)
    (hq0 : 0 ≤ q) (hqB : q ≤ Bc) (hCs : 0 ≤ Cs) (hCsB : Cs ≤ Bc) (hB1 : 1 ≤ Bc) (hy0 : 0 ≤ x * t)
    (hyB : x * t ≤ Bc) (hd1 : 0 ≤ d1) (hd2 : t * Xd ≤ d2) (hd20 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    t' * N ≤ 20 * Bc ^ 4 * (d1 + d2 + d3) := by
  have hB0 : 0 ≤ Bc := zero_le_one.trans hB1
  have hB34 : Bc ^ 3 ≤ Bc ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB14 : Bc ≤ Bc ^ 4 := by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 4 by norm_num)
  have hQ : t' * N ≤ 4 * (q * Cs * (x * t) * d1) + 16 * (Cs ^ 2 * q * (x * t) * d1) + 4 * (Cs ^ 2 * (x * t) * d3) +
      4 * (Cs * (t * Xd)) := by
    refine (mul_le_mul_of_nonneg_left hN ht').trans (le_of_eq ?_)
    linear_combination (q * d1 * Cs * 2 * x + 2 * (Cs ^ 2 * (4 * (q * d1) + d3)) * 2 * x +
      2 * Cs * (q * d1) * x + 2 * Cs * 2 * Xd) * hrr
  have m1 : q * Cs * (x * t) * d1 ≤ Bc ^ 4 * d1 := by
    refine mul_le_mul_of_nonneg_right ?_ hd1
    calc q * Cs * (x * t) ≤ Bc * Bc * Bc := mul_le_mul (mul_le_mul hqB hCsB hCs hB0) hyB hy0 (mul_nonneg hB0 hB0)
      _ = Bc ^ 3 := by ring
      _ ≤ Bc ^ 4 := hB34
  have m2 : Cs ^ 2 * q * (x * t) * d1 ≤ Bc ^ 4 * d1 := by
    refine mul_le_mul_of_nonneg_right ?_ hd1
    calc Cs ^ 2 * q * (x * t) ≤ Bc ^ 2 * Bc * Bc :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hCs hCsB 2) hqB hq0 (by positivity)) hyB hy0 (by positivity)
      _ = Bc ^ 4 := by ring
  have m3 : Cs ^ 2 * (x * t) * d3 ≤ Bc ^ 4 * d3 := by
    refine mul_le_mul_of_nonneg_right ?_ hd3
    calc Cs ^ 2 * (x * t) ≤ Bc ^ 2 * Bc := mul_le_mul (pow_le_pow_left₀ hCs hCsB 2) hyB hy0 (by positivity)
      _ = Bc ^ 3 := by ring
      _ ≤ Bc ^ 4 := hB34
  have m4 : Cs * (t * Xd) ≤ Bc ^ 4 * d2 :=
    (mul_le_mul_of_nonneg_left hd2 hCs).trans (mul_le_mul_of_nonneg_right (hCsB.trans hB14) hd20)
  have z2 := mul_nonneg (by positivity : (0 : ℝ) ≤ Bc ^ 4) hd20
  have z3 := mul_nonneg (by positivity : (0 : ℝ) ≤ Bc ^ 4) hd3
  linarith

/-- The bound on `‖[C_{τ'}]‖_{τ'}`. -/
lemma arith_C {K Cs q q4 d1 d2 d3 lg Bc : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 1 / 2) (hCs : 0 ≤ Cs) (hCsB : Cs ≤ Bc)
    (hq0 : 0 ≤ q) (hqB : q ≤ Bc) (hq40 : 0 ≤ q4) (hq4B : q4 ≤ Bc) (hlg : 0 ≤ lg) (hlgB : lg ≤ Bc) (hB1 : 1 ≤ Bc)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    (1 + K) * (1 + K) * (Cs * (d3 + 4 * (q * d1))) + 4 * q4 * d1 * (1 + K) * lg + (1 + K) * (4 * q4 * d1) * lg ≤
      24 * Bc ^ 4 * (d1 + d2 + d3) := by
  have hB0 : 0 ≤ Bc := zero_le_one.trans hB1
  have hB14 : Bc ≤ Bc ^ 4 := by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 4 by norm_num)
  have hB24 : Bc ^ 2 ≤ Bc ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hk2 : 1 + K ≤ 3 / 2 := by linarith
  have hka : 0 ≤ 1 + K := by linarith
  have hk3 : (1 + K) * (1 + K) ≤ 3 := (mul_le_mul hk2 hk2 hka (by norm_num)).trans (by norm_num)
  have n1 : Cs * (d3 + 4 * (q * d1)) ≤ Bc * (d3 + 4 * (Bc * d1)) :=
    mul_le_mul hCsB (by gcongr) (add_nonneg hd3 (mul_nonneg (by norm_num) (mul_nonneg hq0 hd1))) hB0
  have n2 : (1 + K) * (1 + K) * (Cs * (d3 + 4 * (q * d1))) ≤ 3 * (Bc * (d3 + 4 * (Bc * d1))) :=
    mul_le_mul hk3 n1 (mul_nonneg hCs (add_nonneg hd3 (mul_nonneg (by norm_num) (mul_nonneg hq0 hd1))))
      (by norm_num)
  have n3 : 4 * q4 * d1 * (1 + K) * lg ≤ 4 * Bc * d1 * (3 / 2) * Bc := by gcongr
  have n4 : (1 + K) * (4 * q4 * d1) * lg ≤ 3 / 2 * (4 * Bc * d1) * Bc := by gcongr
  have p1 : Bc * d3 ≤ Bc ^ 4 * d3 := mul_le_mul_of_nonneg_right hB14 hd3
  have p2 : Bc ^ 2 * d1 ≤ Bc ^ 4 * d1 := mul_le_mul_of_nonneg_right hB24 hd1
  have z2 := mul_nonneg (by positivity : (0 : ℝ) ≤ Bc ^ 4) hd2
  have z3 := mul_nonneg (by positivity : (0 : ℝ) ≤ Bc ^ 4) hd3
  have e1 : 3 * (Bc * (d3 + 4 * (Bc * d1))) = 3 * (Bc * d3) + 12 * (Bc ^ 2 * d1) := by ring
  have e2 : 4 * Bc * d1 * (3 / 2) * Bc = 6 * (Bc ^ 2 * d1) := by ring
  have e3 : 3 / 2 * (4 * Bc * d1) * Bc = 6 * (Bc ^ 2 * d1) := by ring
  linarith

/-- The final assembly in `[0, ∞]`. -/
lemma arith_assemble {b d1 d2 d3 B4 : ℝ} {C : ENNReal} (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (hB : 1 ≤ B4) (hb : b ≤ 20 * B4 * (d1 + d2 + d3)) (hC : C ≤ ENNReal.ofReal (24 * B4 * (d1 + d2 + d3))) :
    ENNReal.ofReal d1 + ENNReal.ofReal b + C ≤
      ENNReal.ofReal (48 * B4) * (ENNReal.ofReal d1 + ENNReal.ofReal d2 + ENNReal.ofReal d3) := by
  have hB0 : 0 ≤ B4 := zero_le_one.trans hB
  calc _ ≤ ENNReal.ofReal d1 + ENNReal.ofReal (20 * B4 * (d1 + d2 + d3)) +
        ENNReal.ofReal (24 * B4 * (d1 + d2 + d3)) := add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hb)) hC
    _ ≤ ENNReal.ofReal (48 * B4 * (d1 + d2 + d3)) := by
        rw [← ENNReal.ofReal_add hd1 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have z1 : 1 * d1 ≤ B4 * d1 := mul_le_mul_of_nonneg_right hB hd1
        have z2 := mul_nonneg hB0 hd2
        have z3 := mul_nonneg hB0 hd3
        linarith
    _ = _ := by
        rw [← ENNReal.ofReal_add hd1 hd2, ← ENNReal.ofReal_add (by positivity) hd3,
          ← ENNReal.ofReal_mul (by positivity)]

end QD.Continuation
