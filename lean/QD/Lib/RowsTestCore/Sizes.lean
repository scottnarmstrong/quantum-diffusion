module

public import QD.Defs.M13.Rows
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 18.6: the lengths on the last interval (§18.3)

With `h_b = r J^{-ν₂}`, `τ_b = h_b^{-2} - η`, `s_b = 1 - τ_b` and `J^{-ν₁} ≤ r²η`, `r ≥ J^{200}`: for `s_b ≤ s ≤ 1` the length
`h = (1 - s + η)^{-1/2}` satisfies `J² ≤ h_b ≤ h ≤ η^{-1/2} ≤ r⁴` (the ranges required by Lemma 18.4 and Lemma 18.5).
-/

public section

namespace QD.Lib.RowsTestCore

/-- The largest length on the last interval, `η^{-1/2}`. -/
@[expose] noncomputable def hEta (η : ℝ) : ℝ := η ^ (-(1 / 2 : ℝ))

lemma lastLength_pos {r J ν₂ : ℝ} (hr : 0 < r) (hJ : 0 < J) : 0 < lastLength r J ν₂ :=
  mul_pos hr (Real.rpow_pos_of_pos hJ _)

/-- `h_b ≥ J²` for `r ≥ J^{200}` and `ν₂ ≤ 198`. -/
lemma sq_le_lastLength {r J ν₂ : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν₂ : ν₂ ≤ 198) :
    J ^ (2 : ℝ) ≤ lastLength r J ν₂ := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  unfold lastLength
  calc J ^ (2 : ℝ) ≤ J ^ ((200 : ℝ) + -ν₂) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
    _ = J ^ (200 : ℝ) * J ^ (-ν₂) := Real.rpow_add hJ0 _ _
    _ ≤ r * J ^ (-ν₂) := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hJ0.le _)

/-- The length at a time of the last interval lies between `h_b` and `η^{-1/2}`. -/
lemma height_bounds {r J ν₂ η : ℝ} (hr : 0 < r) (hJ : 0 < J) (hη : 0 < η) {s : ℝ}
    (hs : lastTime r J ν₂ η ≤ s) (hs1 : s ≤ 1) :
    lastLength r J ν₂ ≤ heightLength (1 - s) η ∧ heightLength (1 - s) η ≤ hEta η := by
  have hL := lastLength_pos (ν₂ := ν₂) hr hJ
  unfold heightLength hEta
  have h1 : η ≤ 1 - s + η := by linarith
  have h2 : 1 - s + η ≤ lastLength r J ν₂ ^ (-2 : ℝ) := by
    unfold lastTime lastTau at hs
    linarith
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos hη h1 (by norm_num)⟩
  calc lastLength r J ν₂ = (lastLength r J ν₂ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hL.le]
        norm_num
    _ ≤ (1 - s + η) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)

/-- `η^{-1/2} ≤ r J^{ν₁/2}` when `J^{-ν₁} ≤ r²η`. -/
lemma hEta_le {r J ν₁ η : ℝ} (hr : 0 < r) (hJ : 0 < J) (h : J ^ (-ν₁) ≤ r ^ 2 * η) :
    hEta η ≤ r * J ^ (ν₁ / 2) := by
  unfold hEta
  have hp : 0 < J ^ (-ν₁) * (r ^ 2)⁻¹ := mul_pos (Real.rpow_pos_of_pos hJ _) (inv_pos.2 (pow_pos hr 2))
  have hle : J ^ (-ν₁) * (r ^ 2)⁻¹ ≤ η := by
    rw [mul_inv_le_iff₀ (pow_pos hr 2)]
    linarith
  refine (Real.rpow_le_rpow_of_nonpos hp hle (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hJ.le _) (inv_nonneg.2 (pow_nonneg hr.le 2)), ← Real.rpow_mul hJ.le,
    Real.inv_rpow (pow_nonneg hr.le 2), ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num
  rw [Real.rpow_neg hr.le, Real.rpow_one, inv_inv, mul_comm]
  congr 1
  ring_nf

/-- `η^{-1/2} ≤ ⌈r⁴⌉` for `r ≥ J ≥ 1` and `ν₁ ≤ 2`. -/
lemma hEta_le_side {r J ν₁ η : ℝ} (hJ : 1 ≤ J) (hrJ : J ≤ r) (hν₁ : ν₁ ≤ 2)
    (h : J ^ (-ν₁) ≤ r ^ 2 * η) : hEta η ≤ (⌈r ^ 4⌉₊ : ℝ) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hr : 0 < r := hJ0.trans_le hrJ
  have hr1 : 1 ≤ r := hJ.trans hrJ
  refine (hEta_le hr hJ0 h).trans ((?_ : r * J ^ (ν₁ / 2) ≤ r ^ 4).trans (Nat.le_ceil _))
  have h1 : J ^ (ν₁ / 2) ≤ J := by
    calc J ^ (ν₁ / 2) ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
      _ = J := Real.rpow_one J
  have h2 : r ≤ r ^ 3 := by nlinarith [pow_le_pow_right₀ hr1 (show 1 ≤ 3 by norm_num)]
  calc r * J ^ (ν₁ / 2) ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left ((h1.trans hrJ).trans h2) hr.le
    _ = r ^ 4 := by ring

/-- `s_J < s_b < 1` gives `1 - s_b = τ_b` and `τ_b > 0`. -/
lemma one_sub_sb {r J ν₂ η : ℝ} (h0 : 0 < lastTime r J ν₂ η) (h1 : lastTime r J ν₂ η < 1) :
    1 - (((lastTime r J ν₂ η).toNNReal : NNReal) : ℝ) = lastTau r J ν₂ η ∧ 0 < lastTau r J ν₂ η := by
  rw [Real.coe_toNNReal _ h0.le]
  unfold lastTime at h1 ⊢
  constructor <;> linarith

end QD.Lib.RowsTestCore
