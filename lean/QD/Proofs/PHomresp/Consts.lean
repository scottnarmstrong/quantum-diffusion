module

public import QD.Proofs.PHomresp.Det

/-!
# Proposition 16.3: the errors in terms of a large and a small quantity

`errU_le`, `errM_le`: once every large factor of the errors is at most `Z ≥ 1` and every small factor at most `ε₀`, the errors
are at most `2^{40} Z⁴ ε₀` and `2^{23} Z² ε₀`.
-/

@[expose] public section

namespace QD.PHomresp

/-- **The first error.** -/
theorem errU_le {cst r J εI CA Rc δ Cc κ Cb Pu K ρ Z ε₀ : ℝ} {ℓ : ℕ} {ζ : ℂ} (hr : 0 < r) (hJ : 0 ≤ J) (hZ : 1 ≤ Z)
    (hε₀ : 0 ≤ ε₀) (hεI : 0 ≤ εI) (hCA : 0 ≤ CA) (hRc : 0 ≤ Rc) (hδ : 0 ≤ δ) (hCc : 0 ≤ Cc) (hκ : κ ≤ 1)
    (hCb : 0 ≤ Cb) (hPu0 : 0 ≤ Pu) (hK0 : 0 ≤ K) (hm0 : 0 < min (cst / 2) (ζ.re / 2))
    (hP : 2 ^ 3 * Cb * Pu ≤ Z) (hPu : Pu ≤ Z) (hζ : ‖ζ‖ ≤ Z) (hρ : |ρ| ≤ 2) (hm : (min (cst / 2) (ζ.re / 2))⁻¹ ≤ Z)
    (hKK : K * (1 + K) ^ 10 ≤ Z)
    (h1 : (CA * Rc + 1) / r ≤ ε₀) (h2 : εI * CA ≤ ε₀) (h3 : (1 + J) / r ≤ ε₀) (h4 : CA * Rc / r ≤ ε₀) (h5 : δ ≤ ε₀)
    (h6 : Cc * J ^ (101 : ℝ) * CA / r ≤ ε₀) (h7 : 1 / r ≤ ε₀) (h9 : (CA * Rc + J * CA) / r ≤ ε₀)
    (h10 : 3 * (ℓ : ℝ) / r ≤ ε₀) (h11 : εI ≤ ε₀) (h12 : CA * Rc * (1 + J) / r ≤ ε₀) :
    errU cst r J εI CA Rc δ Cc κ Cb Pu K ρ ℓ ζ ≤ 2 ^ 40 * Z ^ 4 * ε₀ := by
  have hP0 : 0 ≤ 2 ^ 3 * Cb * Pu := by positivity
  have hZ0 : 0 ≤ Z := by linarith
  have hJr : J / r ≤ ε₀ := le_trans (div_le_div_of_nonneg_right (by linarith) hr.le) h3
  have hJ101 : 0 ≤ J ^ (101 : ℝ) := Real.rpow_nonneg hJ _
  have hsk : √κ ≤ 1 := Real.sqrt_le_one.mpr hκ
  have hsk' : √(2 ^ 10 * κ) ≤ 2 ^ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  -- the residual error
  have hS6 : (CA * Rc + 1) / r + εI * CA + 1 * (1 + J) / r + CA * Rc / r + δ + Cc * J ^ (101 : ℝ) * CA / r ≤ 6 * ε₀ := by
    rw [one_mul]
    linarith
  have hB : (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) ≤ 11 * Z ^ 2 := by
    have h1 : ‖ζ‖ * |ρ| ≤ Z * 2 := mul_le_mul hζ hρ (abs_nonneg _) hZ0
    have h2 : (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) ≤ (9 * 1 + Z * 2) * Z :=
      mul_le_mul (by linarith) hP hP0 (by linarith)
    have h3 : Z ≤ Z ^ 2 := le_self_pow₀ hZ (by norm_num)
    have h4 : Z * Z = Z ^ 2 := by ring
    linarith
  have hPh : ‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10 ≤ 2 * Z ^ 2 := by
    have h1 : ‖ζ‖ * (2 ^ 3 * Cb * Pu) ≤ Z * Z := mul_le_mul hζ hP hP0 hZ0
    have h3 : Z ≤ Z ^ 2 := le_self_pow₀ hZ (by norm_num)
    have h4 : Z * Z = Z ^ 2 := by ring
    linarith
  have hDf : 2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r) ≤ 2 ^ 10 * Z * ε₀ := by
    have : 0 ≤ 3 * (ℓ : ℝ) / r := by positivity
    have := mul_le_mul hKK h10 this hZ0
    linarith
  have hR : resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu)) (CA * Rc + J * CA) κ
      (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI (CA * Rc) δ ζ ≤ 2 ^ 28 * Z ^ 3 * ε₀ := by
    unfold resErr
    have t1 : 2 ^ 24 * (2 ^ 3 * Cb * Pu) * ((CA * Rc + 1) / r + εI * CA + 1 * (1 + J) / r + CA * Rc / r + δ +
        Cc * J ^ (101 : ℝ) * CA / r) ≤ 2 ^ 24 * Z * (6 * ε₀) := by
      have h0 : 0 ≤ (CA * Rc + 1) / r + εI * CA + 1 * (1 + J) / r + CA * Rc / r + δ + Cc * J ^ (101 : ℝ) * CA / r := by
        positivity
      have := mul_le_mul hP hS6 h0 hZ0
      linarith
    have t2 : 6 * ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu)) / r ≤ 6 * (11 * Z ^ 2) * ε₀ := by
      have h0 : 0 ≤ (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) := by positivity
      have := mul_le_mul hB h7 (by positivity) (by positivity)
      rw [mul_div_assoc, show (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) / r = (9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu) * (1 / r) by ring]
      linarith
    have t3 : 54 * 1 * (2 ^ 3 * Cb * Pu) * J / r ≤ 54 * Z * ε₀ := by
      have := mul_le_mul hP hJr (by positivity) hZ0
      rw [show 54 * 1 * (2 ^ 3 * Cb * Pu) * J / r = 54 * ((2 ^ 3 * Cb * Pu) * (J / r)) by ring]
      linarith
    have t4 : 2 ^ 12 * ‖ζ‖ * (2 ^ 3 * Cb * Pu) * (CA * Rc + J * CA) / r ≤ 2 ^ 12 * Z * Z * ε₀ := by
      have a1 : ‖ζ‖ * (2 ^ 3 * Cb * Pu) ≤ Z * Z := mul_le_mul hζ hP hP0 hZ0
      have := mul_le_mul a1 h9 (by positivity) (by positivity)
      rw [show 2 ^ 12 * ‖ζ‖ * (2 ^ 3 * Cb * Pu) * (CA * Rc + J * CA) / r = 2 ^ 12 * (‖ζ‖ * (2 ^ 3 * Cb * Pu) * ((CA * Rc + J * CA) / r)) by ring]
      linarith
    have t5 : 6 * √κ * (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) ≤ 6 * (2 ^ 10 * Z * ε₀) := by
      have h0 : 0 ≤ 2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r) := by positivity
      have := mul_le_mul hsk hDf h0 zero_le_one
      linarith
    have t6 : 2 ^ 21 * (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) * (εI + CA * Rc * (1 + J) / r + δ) ≤ 2 ^ 21 * (2 * Z ^ 2) * (3 * ε₀) := by
      have h0 : 0 ≤ εI + CA * Rc * (1 + J) / r + δ := by positivity
      have := mul_le_mul hPh (show εI + CA * Rc * (1 + J) / r + δ ≤ 3 * ε₀ by linarith) h0 (by positivity)
      linarith
    have hZ2 : Z ≤ Z ^ 2 := le_self_pow₀ hZ (by norm_num)
    have hZ3 : Z ^ 2 ≤ Z ^ 3 := pow_le_pow_right₀ hZ (by norm_num)
    have e1 : Z * ε₀ ≤ Z ^ 3 * ε₀ := mul_le_mul_of_nonneg_right (hZ2.trans hZ3) hε₀
    have e2 : Z ^ 2 * ε₀ ≤ Z ^ 3 * ε₀ := mul_le_mul_of_nonneg_right hZ3 hε₀
    have e3 : Z * Z = Z ^ 2 := by ring
    have e0 : 0 ≤ Z ^ 3 * ε₀ := by positivity
    linarith only [t1, t2, t3, t4, t5, t6, e1, e2, e3, e0]
  have hR0 : 0 ≤ resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu)) (CA * Rc + J * CA) κ
      (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI (CA * Rc) δ ζ := by
    unfold resErr
    positivity
  unfold errU
  have u1 : 2 * resErr (2 ^ 3 * Cb * Pu) r J 1 εI (CA * Rc + 1) CA (CA * Rc) δ Cc CA ((9 * 1 + ‖ζ‖ * |ρ|) * (2 ^ 3 * Cb * Pu)) (CA * Rc + J * CA) κ
      (2 ^ 10 * (K * (1 + K) ^ 10) * (3 * ℓ / r)) (‖ζ‖ * (2 ^ 3 * Cb * Pu) + K * (1 + K) ^ 10) εI (CA * Rc) δ ζ /
        min (cst / 2) (ζ.re / 2) ≤ 2 * (2 ^ 28 * Z ^ 3 * ε₀) * Z := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith) hm (inv_nonneg.2 hm0.le) (by positivity)
  have u2 : 2 ^ 11 * (2 ^ 3 * Cb * Pu) * (CA * Rc + J * CA) / r ≤ 2 ^ 11 * Z * ε₀ := by
    have := mul_le_mul hP h9 (by positivity) hZ0
    rw [show 2 ^ 11 * (2 ^ 3 * Cb * Pu) * (CA * Rc + J * CA) / r = 2 ^ 11 * ((2 ^ 3 * Cb * Pu) * ((CA * Rc + J * CA) / r)) by ring]
    linarith
  have u3 : 6 * Pu / r ≤ 6 * Z * ε₀ := by
    have := mul_le_mul hPu h7 (by positivity) hZ0
    rw [show 6 * Pu / r = 6 * (Pu * (1 / r)) by ring]
    linarith
  have u4 : 6 * (2 ^ 10 * Pu * (3 * ℓ / r)) * √(2 ^ 10 * κ) ≤ 6 * (2 ^ 10 * Z * ε₀) * 2 ^ 5 := by
    have a1 := mul_le_mul hPu h10 (by positivity) hZ0
    have a2 : 0 ≤ 2 ^ 10 * Pu * (3 * ℓ / r) := by positivity
    have := mul_le_mul (show 2 ^ 10 * Pu * (3 * ℓ / r) ≤ 2 ^ 10 * Z * ε₀ by linarith) hsk' (Real.sqrt_nonneg _)
      (by positivity)
    linarith
  have hZ4 : Z ≤ Z ^ 4 := by simpa using pow_le_pow_right₀ hZ (show 1 ≤ 4 by norm_num)
  have e1 : Z * ε₀ ≤ Z ^ 4 * ε₀ := mul_le_mul_of_nonneg_right hZ4 hε₀
  have e2 : 2 * (2 ^ 28 * Z ^ 3 * ε₀) * Z = 2 ^ 29 * (Z ^ 4 * ε₀) := by ring
  have e0 : 0 ≤ Z ^ 4 * ε₀ := by positivity
  linarith only [u1, u2, u3, u4, e1, e2, e0]

/-- **The mass errors.** -/
theorem errM_le {r εI CA Rc δ Pu K ρ κ Z ε₀ : ℝ} {ℓ : ℕ} (hr : 0 < r) (hZ : 1 ≤ Z) (hε₀ : 0 ≤ ε₀)
    (hCA : 0 ≤ CA) (hRc : 0 ≤ Rc) (hδ : 0 ≤ δ) (hκ : κ ≤ 1) (hPu0 : 0 ≤ Pu) (hK0 : 0 ≤ K)
    (hPh : 2 * K * Pu ≤ Z) (hK5 : (2 * K + 5) ^ 3 ≤ Z) (hρ : |ρ| ≤ 2)
    (h4 : CA * Rc / r ≤ ε₀) (h5 : δ ≤ ε₀) (h7 : 1 / r ≤ ε₀) (h10 : 3 * (ℓ : ℝ) / r ≤ ε₀) (h11 : εI ≤ ε₀) :
    errM r εI CA Rc δ Pu K ρ ≤ 2 ^ 22 * Z ^ 2 * ε₀ ∧
      errM r εI CA Rc δ Pu K ρ + 27 * (2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) * √(2 ^ 10 * κ)) ≤ 2 ^ 23 * Z ^ 2 * ε₀ := by
  have hZ0 : 0 ≤ Z := by linarith
  have hP0 : 0 ≤ 2 * K * Pu := by positivity
  have hsk' : √(2 ^ 10 * κ) ≤ 2 ^ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have a1 : εI * (2 * K * Pu) ≤ Z * ε₀ := by linarith [mul_le_mul h11 hPh hP0 hε₀]
  have a2 : 3 * 2 ^ 15 * (2 * K * Pu) * (CA * Rc) / r ≤ 3 * 2 ^ 15 * (Z * ε₀) := by
    have := mul_le_mul hPh h4 (by positivity) hZ0
    rw [show 3 * 2 ^ 15 * (2 * K * Pu) * (CA * Rc) / r = 3 * 2 ^ 15 * (2 * K * Pu * (CA * Rc / r)) by ring]
    linarith
  have a3 : 2 ^ 5 * (2 * K * Pu) * δ ≤ 2 ^ 5 * (Z * ε₀) := by linarith [mul_le_mul hPh h5 hδ hZ0]
  have a4 : |ρ| * (2 * (2 * K + 5) ^ 3 * (2 * K * Pu) / r) ≤ 2 * (2 * (Z * Z) * ε₀) := by
    have b1 := mul_le_mul hK5 hPh hP0 hZ0
    have b2 := mul_le_mul b1 h7 (by positivity) (by positivity)
    have b3 : 2 * (2 * K + 5) ^ 3 * (2 * K * Pu) / r ≤ 2 * (Z * Z) * ε₀ := by
      rw [show 2 * (2 * K + 5) ^ 3 * (2 * K * Pu) / r = 2 * ((2 * K + 5) ^ 3 * (2 * K * Pu) * (1 / r)) by ring]
      linarith
    exact mul_le_mul hρ b3 (by positivity) (by norm_num)
  have a5 : 27 * (2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) * √(2 ^ 10 * κ)) ≤ 27 * (2 ^ 10 * (Z * ε₀) * 2 ^ 5) := by
    have b1 := mul_le_mul hPh h10 (by positivity) hZ0
    have b2 : 0 ≤ 2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) := by positivity
    have := mul_le_mul (show 2 ^ 10 * (2 * K * Pu) * (3 * ℓ / r) ≤ 2 ^ 10 * (Z * ε₀) by linarith) hsk'
      (Real.sqrt_nonneg _) (by positivity)
    linarith
  have hZ2 : Z ≤ Z ^ 2 := le_self_pow₀ hZ (by norm_num)
  have e1 : Z * ε₀ ≤ Z ^ 2 * ε₀ := mul_le_mul_of_nonneg_right hZ2 hε₀
  have e3 : Z * Z = Z ^ 2 := by ring
  have e0 : 0 ≤ Z ^ 2 * ε₀ := by positivity
  unfold errM
  constructor
  · linarith only [a1, a2, a3, a4, e1, e3, e0]
  · linarith only [a1, a2, a3, a4, a5, e1, e3, e0]

end QD.PHomresp
