module

public import QD.Proofs.Blocks.Core5

/-!
# Proposition 21.1, the exponent bookkeeping of the deterministic core

With `z = r^{β/1200}` (so `K = z³`, `R = z³⁰⁰`, `δ'/δ ≤ z⁻⁶⁰⁰`, `ρ = z²⁴⁰⁰`, `|q| ≤ z¹⁵`,
`r²δ' = z⁶⁰⁰`, and the increments, the far sums, `h` and `ε_N` small powers), `coreBnd ≤ δ z⁻⁷⁵ = δ r^{-β/16}` once
`z²⁵` exceeds a constant.
-/

@[expose] public section

open MeasureTheory

namespace QD.Blocks

lemma pow_div_pow_le {z : ℝ} (hz : 1 ≤ z) {m n k : ℕ} (h : m + k ≤ n) : z ^ m / z ^ n ≤ 1 / z ^ k := by
  have h0 : 0 < z := lt_of_lt_of_le one_pos hz
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ hz h

lemma inv_pow_le_inv_pow {z : ℝ} (hz : 1 ≤ z) {m n : ℕ} (h : m ≤ n) : 1 / z ^ n ≤ 1 / z ^ m := by
  have h0 : 0 < z := lt_of_lt_of_le one_pos hz
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hz h)

/-- The constant of `errE2`. -/
noncomputable def cE2 (T : ℝ) : ℝ :=
  8 + 864 * (T * sF + sF1) / sF + 36 * sF1 / sF + 27 * T

lemma errE2_le {z sfar h ρ K εN T Qb rr : ℝ} (hz : 1 ≤ z) (hs : sfar ≤ 1 / z ^ 200) (hh0 : 0 ≤ h)
    (hh : h ≤ 1 / z ^ 3000) (hρ : ρ = z ^ 2400) (hK : K = z ^ 3) (hN : εN ≤ 1 / z ^ 200)
    (hQ : Qb = z ^ 15) (hrr : rr = z ^ 600) (hT : 0 ≤ T) :
    errE2 sfar h ρ (2 * K) εN T Qb rr ≤ cE2 T / z ^ 100 := by
  have h0 : 0 < z := lt_of_lt_of_le one_pos hz
  have hsF : 0 < sF := integral_fhat_sq_pos
  have hsF1 := sF1_nonneg
  have hz1 : ∀ n : ℕ, 1 ≤ z ^ n := fun n => one_le_pow₀ hz
  have i200 := inv_pow_le_inv_pow hz (by norm_num : 100 ≤ 200)
  -- the factor `(2K + ε_N)/s_F ≤ 3z³/s_F`
  have hf : (2 * K + εN) / sF ≤ 3 * z ^ 3 / sF := by
    gcongr
    have : 1 / z ^ 200 ≤ 1 := by rw [div_le_one (by positivity)]; exact hz1 200
    nlinarith [hz1 3]
  have t1 : h * ρ * (2 * K) ≤ 2 / z ^ 100 := by
    rw [hρ, hK]
    calc h * z ^ 2400 * (2 * z ^ 3) ≤ 1 / z ^ 3000 * z ^ 2400 * (2 * z ^ 3) := by gcongr
      _ = 2 * (z ^ 2403 / z ^ 3000) := by ring
      _ ≤ 2 * (1 / z ^ 100) :=
          mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 2403) (n := 3000) hz (by norm_num)) (by norm_num)
      _ = 2 / z ^ 100 := by ring
  have t2 : 288 * (T * sF + sF1) / ρ ^ 2 * (3 * z ^ 3 / sF) ≤ 864 * (T * sF + sF1) / sF / z ^ 100 := by
    rw [hρ]
    calc 288 * (T * sF + sF1) / (z ^ 2400) ^ 2 * (3 * z ^ 3 / sF) =
        864 * (T * sF + sF1) / sF * (z ^ 3 / z ^ 4800) := by field_simp; ring
      _ ≤ 864 * (T * sF + sF1) / sF * (1 / z ^ 100) :=
          mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 3) (n := 4800) hz (by norm_num))
            (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hT hsF.le) hsF1)) hsF.le)
      _ = _ := by ring
  have t3 : 3 * (Qb + 1) ^ 2 * sF1 / rr * (3 * z ^ 3 / sF) ≤ 36 * sF1 / sF / z ^ 100 := by
    rw [hQ, hrr]
    have hq1 : (z ^ 15 + 1) ^ 2 ≤ 4 * z ^ 30 := by nlinarith [hz1 15]
    calc 3 * (z ^ 15 + 1) ^ 2 * sF1 / z ^ 600 * (3 * z ^ 3 / sF) ≤ 3 * (4 * z ^ 30) * sF1 / z ^ 600 * (3 * z ^ 3 / sF) := by
          gcongr
      _ = 36 * sF1 / sF * (z ^ 33 / z ^ 600) := by field_simp; ring
      _ ≤ 36 * sF1 / sF * (1 / z ^ 100) :=
          mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 33) (n := 600) hz (by norm_num))
            (div_nonneg (mul_nonneg (by norm_num) hsF1) hsF.le)
      _ = _ := by ring
  have t4 : sF * (h * ρ + T * (3 * h * (2 * Qb + 1))) * (3 * z ^ 3 / sF) ≤ (3 + 27 * T) / z ^ 100 := by
    rw [hρ, hQ]
    have hq : 2 * z ^ 15 + 1 ≤ 3 * z ^ 15 := by linarith [hz1 15]
    calc sF * (h * z ^ 2400 + T * (3 * h * (2 * z ^ 15 + 1))) * (3 * z ^ 3 / sF) ≤
        sF * (1 / z ^ 3000 * z ^ 2400 + T * (3 * (1 / z ^ 3000) * (3 * z ^ 15))) * (3 * z ^ 3 / sF) := by gcongr
      _ = 3 * (z ^ 2403 / z ^ 3000) + 27 * T * (z ^ 18 / z ^ 3000) := by field_simp; ring
      _ ≤ 3 * (1 / z ^ 100) + 27 * T * (1 / z ^ 100) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 2403) (n := 3000) hz (by norm_num)) (by norm_num))
            (mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 18) (n := 3000) hz (by norm_num)) (by linarith))
      _ = _ := by ring
  have hE0 : 0 ≤ 288 * (T * sF + sF1) / ρ ^ 2 + 3 * (Qb + 1) ^ 2 * sF1 / rr +
      sF * (h * ρ + T * (3 * h * (2 * Qb + 1))) := by
    rw [hρ, hQ, hrr]; positivity
  unfold errE2 cE2
  have hm := mul_le_mul_of_nonneg_left hf hE0
  rw [add_mul, add_mul] at hm
  have e : (8 + 864 * (T * sF + sF1) / sF + 36 * sF1 / sF + 27 * T) / z ^ 100 =
      1 / z ^ 100 + 2 / z ^ 100 + 2 * (1 / z ^ 100) + (864 * (T * sF + sF1) / sF / z ^ 100 +
        36 * sF1 / sF / z ^ 100 + (3 + 27 * T) / z ^ 100) := by ring
  rw [e]
  have := hs.trans i200
  have := hN.trans i200
  linarith

/-- The constant of `coreBnd`. -/
noncomputable def cCore (L Cχ Cd c₂ : ℝ) : ℝ :=
  1 + 2 * Cχ ^ 2 * (2 * L + 1) * sF1 / sF +
    2 * Real.pi * (∫ θ, window θ ^ 2) / sF * (2 * Cd ^ 2 * (2 * L + 3) + Cχ ^ 2 * (2 * L + 1)) +
    4 * Real.pi * Cχ ^ 2 * L / sF * c₂

lemma coreBnd_le {z δ δ' εi K L Cχ Cd R e₂ c₂ : ℝ} (hz : 1 ≤ z) (hδ : 0 < δ) (hδ' : 0 < δ')
    (hδδ' : δ' ≤ δ / z ^ 600) (hK : K = z ^ 3) (hεi : εi ≤ 1 / z ^ 100) (hR : R = z ^ 300) (hL : 0 ≤ L)
    (he : e₂ ≤ c₂ / z ^ 100) (hbig : cCore L Cχ Cd c₂ ≤ z ^ 25) :
    coreBnd δ δ' εi K L Cχ Cd R e₂ ≤ δ * (1 / z ^ 75) := by
  have h0 : 0 < z := lt_of_lt_of_le one_pos hz
  have hsF : 0 < sF := integral_fhat_sq_pos
  have hsF1 := sF1_nonneg
  have hI2 : 0 < ∫ θ, window θ ^ 2 := integral_window_sq_pos
  have hz1 : ∀ n : ℕ, 1 ≤ z ^ n := fun n => one_le_pow₀ hz
  have hτ : 1 ≤ δ / δ' := by
    rw [le_div_iff₀ hδ', one_mul]
    exact hδδ'.trans (div_le_self hδ.le (hz1 600))
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the bracket of the `U → W` replacement
  have hX : (δ / δ' / 2 + 1 / 2) * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
      Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) ≤ 2 * Cd ^ 2 * K * (2 * L + 3) * δ' := by
    have e : δ / δ' * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
        Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) = 2 * Cd ^ 2 * K * (2 * L + 3) * δ' := by
      field_simp
      ring
    rw [← e]
    gcongr
    linarith
  have hY : (Cχ ^ 2 * (K * (2 * L * δ + δ')) + Cχ ^ 2 * (K * (2 * L * δ + δ'))) / (2 * (δ / δ')) ≤
      Cχ ^ 2 * K * (2 * L + 1) * δ' := by
    rw [div_le_iff₀ (by positivity)]
    have e : Cχ ^ 2 * K * (2 * L + 1) * δ' * (2 * (δ / δ')) = 2 * (Cχ ^ 2 * (K * ((2 * L + 1) * δ))) := by
      field_simp
    rw [e]
    have : 2 * L * δ + δ' ≤ (2 * L + 1) * δ := by nlinarith [hδδ'.trans (div_le_self hδ.le (hz1 600))]
    have := mul_le_mul_of_nonneg_left this hK0
    have := mul_le_mul_of_nonneg_left this (sq_nonneg Cχ)
    linarith
  have hd' : z ^ 3 * δ' ≤ δ * (1 / z ^ 100) := by
    calc z ^ 3 * δ' ≤ z ^ 3 * (δ / z ^ 600) := by gcongr
      _ = δ * (z ^ 3 / z ^ 600) := by ring
      _ ≤ δ * (1 / z ^ 100) := mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 3) (n := 600) hz (by norm_num)) hδ.le
  have hB0 : 0 ≤ 2 * Cd ^ 2 * (2 * L + 3) + Cχ ^ 2 * (2 * L + 1) := by positivity
  have t3 : 2 * Real.pi * (∫ θ, window θ ^ 2) / sF *
      ((δ / δ' / 2 + 1 / 2) * (Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ) +
          Cd ^ 2 * (δ' / δ) ^ 2 * (K * (2 * L + 3) * δ)) +
        (Cχ ^ 2 * (K * (2 * L * δ + δ')) + Cχ ^ 2 * (K * (2 * L * δ + δ'))) / (2 * (δ / δ'))) ≤
      2 * Real.pi * (∫ θ, window θ ^ 2) / sF * (2 * Cd ^ 2 * (2 * L + 3) + Cχ ^ 2 * (2 * L + 1)) *
        (δ * (1 / z ^ 100)) := by
    rw [mul_assoc (2 * Real.pi * (∫ θ, window θ ^ 2) / sF)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ 2 * Cd ^ 2 * K * (2 * L + 3) * δ' + Cχ ^ 2 * K * (2 * L + 1) * δ' := add_le_add hX hY
      _ = (2 * Cd ^ 2 * (2 * L + 3) + Cχ ^ 2 * (2 * L + 1)) * (z ^ 3 * δ') := by rw [hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' hB0
  have t2 : 2 * δ * (Cχ ^ 2 * (K * (2 * L + 1))) * sF1 / (R * sF) ≤
      2 * Cχ ^ 2 * (2 * L + 1) * sF1 / sF * (δ * (1 / z ^ 100)) := by
    rw [hK, hR]
    calc 2 * δ * (Cχ ^ 2 * (z ^ 3 * (2 * L + 1))) * sF1 / (z ^ 300 * sF) =
        2 * Cχ ^ 2 * (2 * L + 1) * sF1 / sF * (δ * (z ^ 3 / z ^ 300)) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_div_pow_le (m := 3) (n := 300) hz (by norm_num)) hδ.le) ?_
        positivity
  have t4 : 2 * Real.pi / (sF * δ') * (Cχ ^ 2 * (δ' * e₂) * (2 * δ * L)) ≤
      4 * Real.pi * Cχ ^ 2 * L / sF * c₂ * (δ * (1 / z ^ 100)) := by
    calc 2 * Real.pi / (sF * δ') * (Cχ ^ 2 * (δ' * e₂) * (2 * δ * L)) = 4 * Real.pi * Cχ ^ 2 * L / sF * δ * e₂ := by
          field_simp
          ring
      _ ≤ 4 * Real.pi * Cχ ^ 2 * L / sF * δ * (c₂ / z ^ 100) := by gcongr
      _ = _ := by ring
  have t1 : δ * εi ≤ 1 * (δ * (1 / z ^ 100)) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hεi hδ.le
  have hsum : coreBnd δ δ' εi K L Cχ Cd R e₂ ≤ cCore L Cχ Cd c₂ * (δ * (1 / z ^ 100)) := by
    unfold coreBnd cCore
    linarith
  refine hsum.trans ?_
  calc cCore L Cχ Cd c₂ * (δ * (1 / z ^ 100)) ≤ z ^ 25 * (δ * (1 / z ^ 100)) := by gcongr
    _ = δ * (z ^ 25 / z ^ 100) := by ring
    _ ≤ δ * (1 / z ^ 75) := mul_le_mul_of_nonneg_left (pow_div_pow_le (m := 25) (n := 100) hz (by norm_num)) hδ.le

end QD.Blocks
