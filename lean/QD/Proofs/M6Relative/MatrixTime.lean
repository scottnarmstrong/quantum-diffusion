module

public import QD.Defs.M1.Lattice
public import QD.Lib.HeightLength
public import QD.Lib.SiteFacts
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lemma 10.7, matrix part: time integrals, doubling starts and the count of the union bound (proof of Lemma 10.7)

The operator norm of an entrywise time integral is at most the length of the interval times a bound of the integrand; the start
`s_k` of the `k`-th doubling interval is determined by `h(s_k) = 2^k h(0)`, `1 - s_k + η = (1 + η)/4^k`; and the union over the
`O(1 + log M)` doubling intervals of events of probability `2n³exp(-M^{0.96}/2)` is at most `(n+M)^5 exp(-M^{0.96}/2)`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- The operator norm of an entrywise interval integral. -/
lemma norm_of_integral_le {n : Type*} [Fintype n] [DecidableEq n] {f : ℝ → n → n → ℂ} {a b d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hd : ∀ r ∈ Set.Ioc a b, ‖(Matrix.of (f r) : Matrix n n ℂ)‖ ≤ d) :
    ‖(Matrix.of (∫ r in a..b, f r) : Matrix n n ℂ)‖ ≤ d * (b - a) := by
  let L : (n → n → ℂ) →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv (m := n) (n := n) (α := ℂ) ℝ).toLinearMap
  have e : (Matrix.of (∫ r in a..b, f r) : Matrix n n ℂ) = ∫ r in a..b, L (f r) :=
    (L.intervalIntegral_comp_comm hf).symm
  rw [e]
  have h1 : ‖∫ r in a..b, L (f r)‖ ≤ d * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := d) fun r hr => by
      rw [Set.uIoc_of_le hab] at hr
      exact hd r hr
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at h1

/-- The start of the `k`-th doubling interval: `h(s_a) = 2^k h(0)` gives `1 - s_a + η = (1 + η)/4^k`. -/
lemma doubling_start {η sa : ℝ} {k : ℕ} (hη : 0 ≤ η) (hpos : 0 < 1 - sa + η)
    (h : heightLength (1 - sa) η = heightLength 1 η * 2 ^ k) : 1 - sa + η = (1 + η) / 4 ^ k := by
  have h1 : heightLength (1 - sa) η ^ 2 = (heightLength 1 η * 2 ^ k) ^ 2 := by rw [h]
  rw [mul_pow, QD.Lib.HeightLength.heightLength_sq hpos, QD.Lib.HeightLength.heightLength_sq (by linarith),
    ← pow_mul, mul_comm k 2, pow_mul] at h1
  norm_num at h1
  rw [inv_eq_iff_eq_inv, mul_inv, inv_inv] at h1
  rw [h1, div_eq_mul_inv, mul_comm]

/-- The union bound over the doubling intervals. -/
lemma union_count (n M : ℕ) {Cb Cq : ℝ} (hCb : 0 ≤ Cb) (hM : 2 * Cb + 2 ≤ M) (hCq : 5 ≤ Cq) :
    ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) *
        (((n ^ 3 : ℕ) + (n ^ 3 : ℕ) : ℝ) * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2)) ≤
      ((n : ℝ) + M) ^ Cq * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hexp : Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2) = Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
    rw [← Real.rpow_mul_natCast hM0.le, show (0.48 : ℝ) * ((2 : ℕ) : ℝ) = 0.96 by norm_num]
    ring_nf
  have hK : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) ≤ (Cb + 1) * M := by
    have h1 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM0
    have h2 : 0 ≤ Cb * (1 + Real.log M) := mul_nonneg hCb (by linarith [Real.log_nonneg hM1])
    have h3 := Nat.floor_le h2
    push_cast
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * ((n ^ 3 : ℕ) + (n ^ 3 : ℕ) : ℝ) ≤ ((n : ℝ) + M) ^ Cq := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + M := by linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hCq)
    have h5 : ((n : ℝ) + M) ^ (5 : ℝ) = ((n : ℝ) + M) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h5]
    have h6 : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * ((n ^ 3 : ℕ) + (n ^ 3 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 * n ^ 3 := by
      push_cast
      have h7 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      have h8 : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * 2 ≤ (M : ℝ) ^ 2 := by
        push_cast at hK ⊢
        nlinarith
      push_cast at h8
      nlinarith
    refine h6.trans ?_
    have h9 : (M : ℝ) ^ 2 ≤ ((n : ℝ) + M) ^ 2 := pow_le_pow_left₀ hM0.le (by linarith) 2
    have h10 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + M) ^ 3 := pow_le_pow_left₀ hn0 (by linarith) 3
    calc (M : ℝ) ^ 2 * n ^ 3 ≤ ((n : ℝ) + M) ^ 2 * ((n : ℝ) + M) ^ 3 :=
          mul_le_mul h9 h10 (by positivity) (by positivity)
      _ = ((n : ℝ) + M) ^ 5 := by ring
  rw [← mul_assoc, hexp]
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

end QD.M6Relative
