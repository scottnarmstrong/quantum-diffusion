module

public import QD.Defs.M1.Shifted
public import QD.Lib.DoublingScales
public import QD.Lib.BlockRunProfAt
public import QD.Lib.BlockRunIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 10.11: the lengths and the final bound

With `τ(u) = 1 - u + η` and `h(u) = τ(u)^{-1/2}`: the time `s_a` with `h(s_a) = h(s)/ϱ` (`hgt_scale`), and the bound
`bnd` of a row of `Z_s` divided by `√h` (proof of Lemma 10.11): `C_q ϱ^C M^{-0.52}(1 + log M)` from Step 1,
`C_q ϱ^{-1/2}`,
`C_q M^{-0.49} ϱ^2`, `C_q M^{-0.49}` and `C_q ϱ^{-ϑ}` from Step 2.
-/

@[expose] public section

namespace QD.M6Rows

/-- The constants of the bound, fixed before `ϱ` and `M`. -/
structure Consts where
  Cpos : ℝ
  CK : ℝ
  Cf : ℝ
  Cc : ℝ
  Cosc : ℝ
  Cm : ℝ
  c₀ : ℝ
  ϑ : ℝ

/-- The bound of a row of `Z_s` divided by `√h`, with the forcing `ε₁ = C_q M^{-0.52}(1 + log M)` and `e = M^{-0.49}`. -/
noncomputable def Consts.bnd (k : Consts) (ε₁ e ϱ : ℝ) : ℝ :=
  ε₁ * √k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2) + (k.Cpos + k.CK) * √k.Cf / √ϱ +
    ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc * e) + (1 + k.Cpos * k.Cf) / k.c₀ * e * (k.CK * √k.Cf) +
    2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ)

lemma hgt_scale {sa s η ϱ : ℝ} (hϱ : 0 < ϱ) (h : 0 < 1 - s + η) (hsa : 1 - sa + η = ϱ ^ 2 * (1 - s + η)) :
    heightLength (1 - sa) η = heightLength (1 - s) η / ϱ := by
  have e : (ϱ ^ 2) ^ (-(1 / 2 : ℝ)) = ϱ⁻¹ := by
    rw [show ϱ ^ 2 = ϱ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hϱ.le]
    norm_num
    exact Real.rpow_neg_one ϱ
  change (1 - sa + η) ^ (-(1 / 2 : ℝ)) = (1 - s + η) ^ (-(1 / 2 : ℝ)) / ϱ
  rw [hsa, Real.mul_rpow (by positivity) h.le, e]
  ring

/-- The bound of a row for `s_a > 0` (`h(s_a) = h/ϱ`), term by term. -/
lemma numeric_pos (k : Consts) {ε₁ e ϱ H Ha δ τa κ ω : ℝ} (hCpos : 0 ≤ k.Cpos) (hCK : 0 ≤ k.CK) (hCf : 0 ≤ k.Cf)
    (hCc : 0 ≤ k.Cc) (hCosc : 0 ≤ k.Cosc) (hCm : 0 ≤ k.Cm) (hc₀ : 0 < k.c₀) (hε₁ : 0 ≤ ε₁)
    (he : 0 ≤ e) (hϱ : 1 ≤ ϱ) (hH : 0 < H) (hHa : Ha = H / ϱ) (hδH : δ * H ^ 2 ≤ ϱ ^ 2)
    (hδHa : δ * Ha ^ 2 ≤ 1) (hτa : 0 < τa) (hδτ : δ ≤ τa) (hω : 0 ≤ ω) (hωHa : ω * Ha ^ 2 ≤ 1)
    (hκ : k.c₀ * τa ≤ κ) :
    ε₁ * √(k.Cf * H) * Real.exp ((k.Cpos * (k.Cf * H ^ 2) + (H ^ 2 + k.Cc * H ^ 2)) * δ) +
        (k.Cpos + k.CK) * √(k.Cf * Ha) + δ * (k.Cpos * √(k.Cf * Ha) * (k.Cc * e * H ^ 2)) +
        δ * ((e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / κ * (k.CK * √(k.Cf * H)) +
          2 * (k.Cosc * √H / H ^ k.ϑ) * (k.Cpos + k.CK) * (k.Cm * Ha ^ k.ϑ * Ha ^ 2)) ≤
      k.bnd ε₁ e ϱ * √H := by
  have hϱ0 : 0 < ϱ := by linarith
  have hHa0 : 0 < Ha := by rw [hHa]; positivity
  have hsH := Real.sqrt_pos.2 hH
  have hsCf := Real.sqrt_nonneg k.Cf
  have eCf : ∀ x, 0 ≤ x → √(k.Cf * x) = √k.Cf * √x := fun x hx => Real.sqrt_mul hCf x
  have hsHa : √Ha = √H / √ϱ := by rw [hHa, Real.sqrt_div hH.le]
  have hHaH : √Ha ≤ √H := by
    rw [hsHa]
    exact div_le_self hsH.le (by rw [Real.one_le_sqrt]; exact hϱ)
  -- Step 1
  have t1 : ε₁ * √(k.Cf * H) * Real.exp ((k.Cpos * (k.Cf * H ^ 2) + (H ^ 2 + k.Cc * H ^ 2)) * δ) ≤
      ε₁ * √k.Cf * Real.exp ((k.Cpos * k.Cf + 1 + k.Cc) * ϱ ^ 2) * √H := by
    have e1 : (k.Cpos * (k.Cf * H ^ 2) + (H ^ 2 + k.Cc * H ^ 2)) * δ = (k.Cpos * k.Cf + 1 + k.Cc) * (δ * H ^ 2) := by
      ring
    rw [e1, eCf H hH.le]
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hδH (by positivity : 0 ≤ k.Cpos * k.Cf + 1 + k.Cc))
    have h0 : 0 ≤ ε₁ * √k.Cf * √H := by positivity
    nlinarith [Real.exp_pos ((k.Cpos * k.Cf + 1 + k.Cc) * (δ * H ^ 2))]
  have t2 : (k.Cpos + k.CK) * √(k.Cf * Ha) = (k.Cpos + k.CK) * √k.Cf / √ϱ * √H := by
    rw [eCf Ha hHa0.le, hsHa]
    ring
  have t3 : δ * (k.Cpos * √(k.Cf * Ha) * (k.Cc * e * H ^ 2)) ≤ ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc * e) * √H := by
    rw [eCf Ha hHa0.le]
    have e1 : δ * (k.Cpos * (√k.Cf * √Ha) * (k.Cc * e * H ^ 2)) = (δ * H ^ 2) * (k.Cpos * √k.Cf * k.Cc * e) * √Ha := by
      ring
    rw [e1]
    have h0 : 0 ≤ k.Cpos * √k.Cf * k.Cc * e := by positivity
    calc (δ * H ^ 2) * (k.Cpos * √k.Cf * k.Cc * e) * √Ha ≤ ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc * e) * √Ha :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδH h0) (Real.sqrt_nonneg _)
      _ ≤ ϱ ^ 2 * (k.Cpos * √k.Cf * k.Cc * e) * √H := mul_le_mul_of_nonneg_left hHaH (by positivity)
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have t4 : δ * ((e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / κ * (k.CK * √(k.Cf * H))) ≤
      (1 + k.Cpos * k.Cf) / k.c₀ * e * (k.CK * √k.Cf) * √H := by
    have h1 : e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e ≤ (1 + k.Cpos * k.Cf) * e := by
      have : ω * (k.Cpos * (k.Cf * Ha ^ 2)) = k.Cpos * k.Cf * (ω * Ha ^ 2) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hωHa (mul_nonneg hCpos hCf)]
    have h2 : δ / κ ≤ 1 / k.c₀ := by
      rw [div_le_div_iff₀ hκ0 hc₀]
      nlinarith
    rw [eCf H hH.le]
    have e1 : δ * ((e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / κ * (k.CK * (√k.Cf * √H))) =
        (δ / κ) * (e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) * (k.CK * √k.Cf * √H) := by
      field_simp
    rw [e1]
    have h3 : 0 ≤ k.CK * √k.Cf * √H := by positivity
    calc (δ / κ) * (e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) * (k.CK * √k.Cf * √H)
        ≤ (1 / k.c₀) * ((1 + k.Cpos * k.Cf) * e) * (k.CK * √k.Cf * √H) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) h3
      _ = (1 + k.Cpos * k.Cf) / k.c₀ * e * (k.CK * √k.Cf) * √H := by ring
  have t5 : δ * (2 * (k.Cosc * √H / H ^ k.ϑ) * (k.Cpos + k.CK) * (k.Cm * Ha ^ k.ϑ * Ha ^ 2)) ≤
      2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) * √H := by
    have hr : Ha ^ k.ϑ / H ^ k.ϑ = ϱ ^ (-k.ϑ) := by
      have e2 : H / ϱ / H = ϱ⁻¹ := by field_simp
      rw [← Real.div_rpow hHa0.le hH.le, hHa, e2, Real.inv_rpow hϱ0.le, Real.rpow_neg hϱ0.le]
    have e1 : δ * (2 * (k.Cosc * √H / H ^ k.ϑ) * (k.Cpos + k.CK) * (k.Cm * Ha ^ k.ϑ * Ha ^ 2)) =
        (δ * Ha ^ 2) * (2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * (Ha ^ k.ϑ / H ^ k.ϑ) * √H) := by
      ring
    rw [e1, hr]
    have h0 : 0 ≤ 2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) * √H := by positivity
    calc (δ * Ha ^ 2) * (2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) * √H)
        ≤ 1 * (2 * k.Cosc * (k.Cpos + k.CK) * k.Cm * ϱ ^ (-k.ϑ) * √H) := mul_le_mul_of_nonneg_right hδHa h0
      _ = _ := one_mul _
  unfold Consts.bnd
  have hsum : δ * ((e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / κ * (k.CK * √(k.Cf * H)) +
      2 * (k.Cosc * √H / H ^ k.ϑ) * (k.Cpos + k.CK) * (k.Cm * Ha ^ k.ϑ * Ha ^ 2)) =
      δ * ((e + ω * (k.Cpos * (k.Cf * Ha ^ 2)) * e) / κ * (k.CK * √(k.Cf * H))) +
      δ * (2 * (k.Cosc * √H / H ^ k.ϑ) * (k.Cpos + k.CK) * (k.Cm * Ha ^ k.ϑ * Ha ^ 2)) := by ring
  rw [hsum]
  nlinarith [t1, t2, t3, t4, t5]

end QD.M6Rows
