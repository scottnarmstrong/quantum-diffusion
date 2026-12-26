module

public import QD.Proofs.ContinuationLocal.Final
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 11.3: the numbers of one level of approximation

Step 4: with `δ = W^{-P}`, `k` a large multiple of `1 + log W` terms of the series
(`k = ⌈P L / c⌉ + 1`, `L ≥ log W`) give the error `(1 - c)^k ≤ W^{-P}`, and the widths `U = (2k + 1)(w + 1)`,
`U₂ = (2k + 1)(3U + 1) + w_𝒬`. Also the asymptotic comparisons used to choose `J₀`.
-/

@[expose] public section

open Filter Topology

namespace QD.ContinuationLocal

/-- The number of terms of the truncated series. -/
noncomputable def kOf (C P L : ℝ) : ℕ :=
  ⌈P * L * ((C + 1) ^ 2 * (2 * C) ^ 2)⌉₊ + 1

/-- The width of the band approximations of the inverses. -/
noncomputable def UOf (k : ℕ) (w : ℝ) : ℝ :=
  (2 * (k : ℝ) + 1) * (w + 1)

/-- The width of the band approximations of the factors of the transforms. -/
noncomputable def U₂Of (k : ℕ) (U wQ : ℝ) : ℝ :=
  (2 * (k : ℝ) + 1) * (3 * U + 1) + wQ

lemma pow_one_sub_le_rpow {t W P : ℝ} {k : ℕ} (_ht0 : 0 < t) (ht1 : t ≤ 1) (hW : 0 < W) (hk : P * Real.log W ≤ t * k) :
    (1 - t) ^ k ≤ W ^ (-P) := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : (1 - t) ^ k ≤ Real.exp (-t) ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hW] at *
  refine h2.trans (Real.exp_le_exp.2 ?_)
  nlinarith

lemma two_kOf_add_one_le {C P L : ℝ} (h : 0 ≤ P * L * ((C + 1) ^ 2 * (2 * C) ^ 2)) :
    2 * (kOf C P L : ℝ) + 1 ≤ 2 * (P * L * ((C + 1) ^ 2 * (2 * C) ^ 2)) + 5 := by
  have := Nat.ceil_lt_add_one h
  unfold kOf
  push_cast
  linarith

lemma radius_le (k : ℕ) {w wQ : ℝ} (hw : 0 ≤ w) :
    12 * UOf k w + 5 * U₂Of k (UOf k w) wQ ≤ 32 * (2 * (k : ℝ) + 1) ^ 2 * (w + 1) + 5 * wQ := by
  unfold U₂Of UOf
  have hk : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hU : 1 ≤ (2 * (k : ℝ) + 1) * (w + 1) := one_le_mul_of_one_le_of_one_le hk (by linarith)
  nlinarith

/-- One level of approximation with `δ = W^{-P}`. -/
theorem level_of {M : ℕ} {W C P L w wQ : ℝ} (hW4 : 4 ≤ W) (hC : 1 ≤ C) (hCW : C ≤ W) (hP : 62 ≤ P)
    (hL : Real.log W ≤ L) (hw : 0 ≤ w) (hwQ : 0 ≤ wQ) (hM1 : 1 ≤ M) (hMW : (M : ℝ) ≤ W ^ 5) :
    Level M W (W ^ (-P)) (UOf (kOf C P L) w) (U₂Of (kOf C P L) (UOf (kOf C P L) w) wQ) w C 5 (kOf C P L) := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  set k := kOf C P L with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK1 : 1 ≤ (C + 1) ^ 2 * (2 * C) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hlog : 0 ≤ Real.log W := Real.log_nonneg hW1
  refine
    { sc := ⟨by linarith, Real.rpow_nonneg hW0.le _, ?_, by norm_num, hM1, hMW⟩
      hW4 := hW4
      hC := hC
      hCW := hCW
      hsmall := ?_
      hk1 := by rw [hkdef]; unfold kOf; omega
      hk := ?_
      hw := hw
      hwU := le_rfl
      hU₂ := by unfold U₂Of; linarith }
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  · rw [show 12 * 5 = ((60 : ℕ) : ℕ) from rfl, ← Real.rpow_natCast, ← Real.rpow_add hW0]
    have h1 : W ^ ((60 : ℕ) + -P : ℝ) ≤ W ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW1 (by push_cast; linarith)
    have h2 : W ^ (-2 : ℝ) = (W ^ 2)⁻¹ := by rw [Real.rpow_neg hW0.le]; norm_cast
    have h3 : C * (W ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2.le) (by linarith : (0 : ℝ) ≤ C)
    linarith
  · refine pow_one_sub_le_rpow (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ hK1) hW0 ?_
    have hc : P * L * ((C + 1) ^ 2 * (2 * C) ^ 2) ≤ k := by
      rw [hkdef]; unfold kOf; push_cast
      linarith [Nat.le_ceil (P * L * ((C + 1) ^ 2 * (2 * C) ^ 2))]
    have hK0 : 0 < ((C + 1) ^ 2 * (2 * C) ^ 2)⁻¹ := inv_pos.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hc hK0.le
    rw [mul_comm (P * L), ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h1
    have h2 : P * Real.log W ≤ P * L := mul_le_mul_of_nonneg_left hL (by linarith)
    linarith

/-! ### Asymptotic comparisons -/

lemma ev_mul_rpow_le (K : ℝ) {a b : ℝ} (hab : a < b) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop K, eventually_gt_atTop 0] with x h1 h2
  calc K * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h2.le _)
    _ = x ^ b := by rw [← Real.rpow_add h2]; ring_nf

lemma ev_log_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound hc, eventually_gt_atTop 1] with x h1 h2
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h2.le),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1

end QD.ContinuationLocal
