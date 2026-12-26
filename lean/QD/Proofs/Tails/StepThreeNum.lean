module

public import QD.Proofs.Tails.Mesh

/-!
# Proposition 20.1, Step 3: the numbers

The mesh of spacing `r^{-8}` in `(E, δ, t, t', q)`, the failure probability at one mesh point from
(Lemma 20.5) at order `m₂` and Markov's inequality, and the interpolation error
(proof of Proposition 20.1).
-/

@[expose] public section

namespace QD.Tails

lemma rpow_pow_eq {r : ℝ} (hr : 0 ≤ r) (a : ℝ) (k : ℕ) : (r ^ a) ^ k = r ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]

/-- **The failure probability at one mesh point**: the bound of (Lemma 20.5) divided by the
`2m₂`-th power of the threshold `r^{-ν_t/3}/(2M)`. -/
lemma inc_numeric {r νt Cc K δ s Q Mr : ℝ} {m₂ : ℕ} (hr : 1 ≤ r) (hν : 0 < νt) (hCc : 0 ≤ Cc) (hK : 0 ≤ K)
    (hMr : 0 < Mr) (hQ0 : 0 ≤ Q) (hQ : Q ≤ r ^ (νt / 20)) (hs : |s| ≤ r ^ (-νt)) (hδ : (r ^ 2)⁻¹ ≤ δ) :
    Cc * (K * r ^ (νt / 100)) ^ (2 * m₂) * Q ^ (2 * m₂) * |s| ^ m₂ * √(max |r ^ 2 * s| δ⁻¹) /
        (r ^ (-(νt / 3)) / (2 * Mr)) ^ (2 * m₂) ≤
      Cc * K ^ (2 * m₂) * (2 * Mr) ^ (2 * m₂) * r ^ (1 - νt * m₂ / 5) := by
  have hr0 : 0 < r := by linarith
  set n : ℝ := (m₂ : ℝ) with hn
  set u : ℝ := r ^ (νt * n / 300) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hr (by positivity)
  have hu0 : 0 < u := by linarith
  have h6 : (r ^ (νt / 100)) ^ (2 * m₂) = u ^ 6 := by
    rw [rpow_pow_eq hr0.le, hu, rpow_pow_eq hr0.le]
    congr 1
    push_cast
    ring
  have h30 : (r ^ (νt / 20)) ^ (2 * m₂) = u ^ 30 := by
    rw [rpow_pow_eq hr0.le, hu, rpow_pow_eq hr0.le]
    congr 1
    push_cast
    ring
  have h300 : (r ^ (-νt)) ^ m₂ = (u ^ 300)⁻¹ := by
    rw [rpow_pow_eq hr0.le, hu, rpow_pow_eq hr0.le, ← Real.rpow_neg hr0.le]
    congr 1
    push_cast
    ring
  have h200 : (r ^ (-(νt / 3))) ^ (2 * m₂) = (u ^ 200)⁻¹ := by
    rw [rpow_pow_eq hr0.le, hu, rpow_pow_eq hr0.le, ← Real.rpow_neg hr0.le]
    congr 1
    push_cast
    ring
  have h60 : r ^ (1 - νt * n / 5) = r * (u ^ 60)⁻¹ := by
    rw [Real.rpow_sub hr0, Real.rpow_one, hu, rpow_pow_eq hr0.le, div_eq_mul_inv]
    rw [show νt * n / 300 * ((60 : ℕ) : ℝ) = νt * n / 5 by push_cast; ring]
  have hsq : √(max |r ^ 2 * s| δ⁻¹) ≤ r := by
    rw [Real.sqrt_le_left hr0.le]
    have h1 : r ^ (-νt) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
    refine max_le ?_ ?_
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg s]
    · have hρ : 0 < (r ^ 2)⁻¹ := by positivity
      rw [inv_le_comm₀ (hρ.trans_le hδ) (by positivity)]
      exact hδ
  have hQp : Q ^ (2 * m₂) ≤ u ^ 30 := h30 ▸ pow_le_pow_left₀ hQ0 hQ _
  have hsp : |s| ^ m₂ ≤ (u ^ 300)⁻¹ := h300 ▸ pow_le_pow_left₀ (abs_nonneg s) hs _
  rw [mul_pow K, h6, div_pow, h200, h60]
  have hM2 : 0 < (2 * Mr) ^ (2 * m₂) := by positivity
  have hnum : Cc * (K ^ (2 * m₂) * u ^ 6) * Q ^ (2 * m₂) * |s| ^ m₂ * √(max |r ^ 2 * s| δ⁻¹) ≤
      Cc * (K ^ (2 * m₂) * u ^ 6) * u ^ 30 * (u ^ 300)⁻¹ * r := by gcongr
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : Cc * (K ^ (2 * m₂) * u ^ 6) * u ^ 30 * (u ^ 300)⁻¹ * r * (2 * Mr) ^ (2 * m₂) =
      Cc * K ^ (2 * m₂) * (2 * Mr) ^ (2 * m₂) * (r * (u ^ 60)⁻¹) * (u ^ 200)⁻¹ * (u ^ 4)⁻¹ := by
    field_simp
  have h4 : (u ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  calc Cc * (K ^ (2 * m₂) * u ^ 6) * Q ^ (2 * m₂) * |s| ^ m₂ * √(max |r ^ 2 * s| δ⁻¹) * (2 * Mr) ^ (2 * m₂)
      ≤ Cc * (K ^ (2 * m₂) * u ^ 6) * u ^ 30 * (u ^ 300)⁻¹ * r * (2 * Mr) ^ (2 * m₂) :=
        mul_le_mul_of_nonneg_right hnum hM2.le
    _ = _ := e
    _ ≤ Cc * K ^ (2 * m₂) * (2 * Mr) ^ (2 * m₂) * (r * (u ^ 60)⁻¹) * (u ^ 200)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

/-- **The interpolation error** at spacing `r^{-8}`. -/
lemma interp3_numeric {r K₀ C₀ Llip : ℝ} (hr : 1 ≤ r) (hC₀ : 0 ≤ C₀) :
    r ^ 2 * K₀ * (2 * (r ^ 8)⁻¹ * (C₀ + 1) * r * K₀ + 2 * √((r ^ 12)⁻¹)) +
        (r ^ 4 * (r ^ 8)⁻¹ * K₀ ^ 2 + r ^ 2 * (2 * K₀ * (Llip * r ^ 2 * (r ^ 8)⁻¹))) ≤
      (2 * K₀ ^ 2 * (C₀ + 1) + 2 * K₀ + K₀ ^ 2 + 2 * K₀ * Llip) * (r ^ 4)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hs : √((r ^ 12)⁻¹) = (r ^ 6)⁻¹ := by
    rw [Real.sqrt_inv, show r ^ 12 = (r ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have e1 : r ^ 2 * (r ^ 6)⁻¹ = (r ^ 4)⁻¹ := by field_simp
  have e2 : r ^ 4 * (r ^ 8)⁻¹ = (r ^ 4)⁻¹ := by field_simp
  have e3 : r ^ 3 * (r ^ 8)⁻¹ ≤ (r ^ 4)⁻¹ := by
    have : r ^ 3 * (r ^ 8)⁻¹ = (r ^ 4)⁻¹ * r⁻¹ := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hr)
  rw [hs]
  have e : r ^ 2 * K₀ * (2 * (r ^ 8)⁻¹ * (C₀ + 1) * r * K₀ + 2 * (r ^ 6)⁻¹) +
        (r ^ 4 * (r ^ 8)⁻¹ * K₀ ^ 2 + r ^ 2 * (2 * K₀ * (Llip * r ^ 2 * (r ^ 8)⁻¹))) =
      2 * K₀ ^ 2 * (C₀ + 1) * (r ^ 3 * (r ^ 8)⁻¹) + 2 * K₀ * (r ^ 2 * (r ^ 6)⁻¹) +
        K₀ ^ 2 * (r ^ 4 * (r ^ 8)⁻¹) + 2 * K₀ * Llip * (r ^ 4 * (r ^ 8)⁻¹) := by ring
  rw [e, e1, e2]
  have : 2 * K₀ ^ 2 * (C₀ + 1) * (r ^ 3 * (r ^ 8)⁻¹) ≤ 2 * K₀ ^ 2 * (C₀ + 1) * (r ^ 4)⁻¹ := by gcongr
  linarith

/-- The number of cubes of the mesh of spacing `r^{-8}` in `(E, δ, t, t', q)`. -/
lemma card_mesh7_le {r Lb T : ℝ} (hr : 1 ≤ r) (hLb : 0 ≤ Lb) (hT : 0 ≤ T) :
    ((meshBox 7 (r ^ 8)⁻¹ (2 + Lb + T + r)).card : ℝ) ≤ (8 + 2 * Lb + 2 * T) ^ 7 * r ^ 63 := by
  have hr0 : 0 < r := by linarith
  refine (card_meshBox_le 7 (by positivity) (by positivity)).trans ?_
  rw [div_inv_eq_mul]
  have h8 : r ^ 8 ≤ r ^ 9 := pow_le_pow_right₀ hr (by norm_num)
  have h1 : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr
  have hb : 2 * (2 + Lb + T + r) * r ^ 8 + 2 ≤ (8 + 2 * Lb + 2 * T) * r ^ 9 := by
    have : r * r ^ 8 = r ^ 9 := by ring
    nlinarith
  calc (2 * (2 + Lb + T + r) * r ^ 8 + 2) ^ 7 ≤ ((8 + 2 * Lb + 2 * T) * r ^ 9) ^ 7 :=
        pow_le_pow_left₀ (by positivity) hb 7
    _ = (8 + 2 * Lb + 2 * T) ^ 7 * r ^ 63 := by ring

end QD.Tails
