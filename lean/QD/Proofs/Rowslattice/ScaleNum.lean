module

public import QD.Proofs.Rowslattice.CubeNum
public import QD.Proofs.Rowslattice.CubeSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import QD.Defs.M10.Strip

/-!
# Proposition 18.2: the numerical conditions at a large scale

Source: ("for `r ≥ C`"). At a level `J` of `r` (`J^{200} ≤ r`), the conditions of the event layer
on the lists, the cube and the heights hold once `J ≥ 2`: `scale_r2`, `scale_small`, `scale_cube`, `scale_times`. The
conditions on `J` alone hold for all large `J` (`eventually_large_J`).
-/

@[expose] public section

open Filter

namespace QD.Rowslattice

/-- `J^{400} ≤ r²` at a level. -/
lemma scale_r2 {J r : ℝ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) : J ^ 400 ≤ r ^ 2 := by
  have h0 : 0 ≤ J ^ (200 : ℝ) := Real.rpow_nonneg (by linarith) _
  have k : J ^ 400 = (J ^ (200 : ℝ)) ^ 2 := by
    rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  rw [k]
  exact pow_le_pow_left₀ h0 hr 2

/-- The heights of the lists are small: `2J^{ν₁}r⁻² ≤ J^{-10}`, and `J^{ν₁} ≤ r²`, `r⁻² ≤ J^{-12}`. -/
lemma scale_small {J r ν₁ : ℝ} (hJ : 2 ≤ J) (hν₁1 : ν₁ ≤ 1) (hr : J ^ (200 : ℝ) ≤ r) :
    2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ J ^ (-10 : ℝ) ∧ J ^ ν₁ ≤ r ^ 2 ∧ (r ^ 2)⁻¹ ≤ etaOf J := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have h400 := scale_r2 hJ1 hr
  have hJ400 : 0 < J ^ 400 := by positivity
  have hr2 : 0 < r ^ 2 := hJ400.trans_le h400
  have hJν : J ^ ν₁ ≤ J := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 hν₁1
  have hJJ : J ≤ J ^ 400 := le_self_pow₀ hJ1 (by norm_num)
  have hneg : ∀ k : ℕ, J ^ (-(k : ℝ)) = (J ^ k)⁻¹ := fun k => by rw [Real.rpow_neg hJ0.le, Real.rpow_natCast]
  refine ⟨?_, (hJν.trans hJJ).trans h400, ?_⟩
  · have e : J ^ (-10 : ℝ) = (J ^ 10)⁻¹ := by exact_mod_cast hneg 10
    rw [e]
    have h2 : 2 * J ^ ν₁ ≤ J ^ 2 := by nlinarith
    have k : J ^ 2 * J ^ 10 ≤ J ^ 400 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hJ1 (by norm_num)
    have hi : (r ^ 2)⁻¹ ≤ (J ^ 400)⁻¹ := inv_anti₀ hJ400 h400
    calc 2 * J ^ ν₁ * (r ^ 2)⁻¹ ≤ J ^ 2 * (J ^ 400)⁻¹ := by gcongr
      _ ≤ (J ^ 10)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hJ400, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact k
  · unfold etaOf
    have e : J ^ (-12 : ℝ) = (J ^ 12)⁻¹ := by exact_mod_cast hneg 12
    rw [e]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hJ1 (by norm_num)).trans h400)

/-- The cube of side `n = ⌈r⁴⌉` at a level: `J^{90} ≤ n`, `n^{-2} ≤ J^{-10}`, `n^{-2} ≤ J^{-ν₁}r^{-2}`, `n ≤ J^{B³}`. -/
lemma scale_cube {J r ν₁ B : ℝ} (hJ : 2 ≤ J) (hν₁1 : ν₁ ≤ 1) (hr : J ^ (200 : ℝ) ≤ r)
    (hrB : r < J ^ (200 * B)) (hB : 1000 ≤ B) :
    J ^ (90 : ℝ) ≤ (⌈r ^ 4⌉₊ : ℝ) ∧ (⌈r ^ 4⌉₊ : ℝ) ^ (-2 : ℝ) ≤ J ^ (-10 : ℝ) ∧
      (⌈r ^ 4⌉₊ : ℝ) ^ (-2 : ℝ) ≤ J ^ (-ν₁) * (r ^ 2)⁻¹ ∧ (⌈r ^ 4⌉₊ : ℝ) ≤ J ^ (B ^ 3) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have h400 := scale_r2 hJ1 hr
  have hJr : J ≤ r := (Real.self_le_rpow_of_one_le hJ1 (by norm_num)).trans hr
  have hr1 : 1 ≤ r := hJ1.trans hJr
  have hr0 : 0 < r := by linarith
  have hn : r ^ 4 ≤ (⌈r ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hr4 : 0 < r ^ 4 := by positivity
  have hn0 : 0 < (⌈r ^ 4⌉₊ : ℝ) := hr4.trans_le hn
  have hneg2 : (⌈r ^ 4⌉₊ : ℝ) ^ (-2 : ℝ) = ((⌈r ^ 4⌉₊ : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hn0.le]; norm_cast
  have hn8 : r ^ 8 ≤ (⌈r ^ 4⌉₊ : ℝ) ^ 2 := by
    calc r ^ 8 = (r ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ hr4.le hn 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k : J ^ (90 : ℝ) ≤ J ^ 400 := by
      rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
    refine k.trans (h400.trans ?_)
    exact (pow_le_pow_right₀ hr1 (by norm_num)).trans hn
  · rw [hneg2, Real.rpow_neg hJ0.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine inv_anti₀ (by positivity) ?_
    refine (pow_le_pow_right₀ hJ1 (by norm_num : 10 ≤ 400)).trans (h400.trans ?_)
    exact (pow_le_pow_right₀ hr1 (by norm_num)).trans hn8
  · rw [hneg2, Real.rpow_neg hJ0.le, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hJν : J ^ ν₁ ≤ r := (by simpa using Real.rpow_le_rpow_of_exponent_le hJ1 hν₁1 : J ^ ν₁ ≤ J).trans hJr
    calc J ^ ν₁ * r ^ 2 ≤ r * r ^ 2 := by gcongr
      _ = r ^ 3 := by ring
      _ ≤ r ^ 8 := pow_le_pow_right₀ hr1 (by norm_num)
      _ ≤ _ := hn8
  · have hc : (⌈r ^ 4⌉₊ : ℝ) ≤ r ^ 4 + 1 := (Nat.ceil_lt_add_one hr4.le).le
    have hJB : J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) * J ≤ J ^ (B ^ 3) := by
      rw [show J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) * J = J ^ (800 * B + 1) by
        rw [Real.rpow_add hJ0, Real.rpow_one, show 800 * B = 200 * B + 200 * B + 200 * B + 200 * B by ring,
          Real.rpow_add hJ0, Real.rpow_add hJ0, Real.rpow_add hJ0]]
      refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
      have hB2 : 1000 * 1000 ≤ B * B := by nlinarith
      nlinarith
    have hb0 : 0 ≤ J ^ (200 * B) := Real.rpow_nonneg hJ0.le _
    have hr4' : r ^ 4 ≤ J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) * J ^ (200 * B) := by
      calc r ^ 4 = r * r * r * r := by ring
        _ ≤ _ := by gcongr
    have hr41 : 1 ≤ r ^ 4 := one_le_pow₀ hr1
    have h1J : r ^ 4 + 1 ≤ r ^ 4 * J := by nlinarith
    calc (⌈r ^ 4⌉₊ : ℝ) ≤ r ^ 4 * J := hc.trans h1J
      _ ≤ _ := by gcongr
      _ ≤ _ := hJB

/-- The comparison times at a level: `lastLength^{-2} ≤ J^{-2}`, and `s_J ≤ s_b ≤ 1` for the heights of the lists. -/
lemma scale_times {J r ν₁ ν₂ : ℝ} (hJ : 2 ≤ J) (hν₂s : ν₂ ≤ 1) (hν₁ : ν₁ ≤ 2 * ν₂)
    (hr : J ^ (200 : ℝ) ≤ r) :
    lastLength r J ν₂ ^ (-2 : ℝ) ≤ J ^ (-2 : ℝ) ∧ ∀ η : ℝ, 0 < η → r ^ 2 * η ≤ J ^ ν₁ →
      (timeOf J).toNNReal ≤ (lastTime r J ν₂ η).toNNReal ∧ lastTime r J ν₂ η ≤ 1 := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hJr : J ^ (1 + ν₂) ≤ r :=
    (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)).trans hr
  have hr0 : 0 < r := (Real.rpow_pos_of_pos hJ0 _).trans_le hJr
  have hL : J ≤ lastLength r J ν₂ := by
    unfold lastLength
    rw [Real.rpow_add hJ0, Real.rpow_one] at hJr
    have := Real.rpow_pos_of_pos hJ0 ν₂
    rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, le_div_iff₀ this]
    exact hJr
  have hL2 : lastLength r J ν₂ ^ (-2 : ℝ) ≤ J ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hJ0 hL (by norm_num)
  refine ⟨hL2, fun η hη hrη => ⟨Real.toNNReal_le_toNNReal (timeOf_le_lastTime hη.le hL2), ?_⟩⟩
  unfold lastTime lastTau lastLength
  have hl0 : 0 < r * J ^ (-ν₂) := mul_pos hr0 (Real.rpow_pos_of_pos hJ0 _)
  have e : (r * J ^ (-ν₂)) ^ (-2 : ℝ) = (r ^ 2)⁻¹ * J ^ (2 * ν₂) := by
    rw [Real.rpow_neg hl0.le, Real.mul_rpow hr0.le (Real.rpow_pos_of_pos hJ0 _).le, ← Real.rpow_mul hJ0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_inv, ← Real.rpow_neg hJ0.le]
    congr 2; push_cast; ring
  rw [e]
  have hr2 : 0 < r ^ 2 := by positivity
  have k : J ^ ν₁ ≤ J ^ (2 * ν₂) := Real.rpow_le_rpow_of_exponent_le hJ1 hν₁
  have k2 : η ≤ (r ^ 2)⁻¹ * J ^ (2 * ν₂) := by
    rw [inv_mul_eq_div, le_div_iff₀ hr2]; linarith
  linarith

/-- **The conditions on `J` alone hold for all large `J`.** -/
lemma eventually_large_J {ν₁ ν₂ K d : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (h4 : 2 * ν₁ < 0.005) (hd : 0 < d) :
    ∀ᶠ J : ℝ in atTop, 2 ≤ J ∧ 2 ≤ J ^ ν₁ ∧ K ≤ J ^ (ν₂ / 20) ∧
      √(1 + (4 * J ^ (2 * ν₁)) ^ 2 / 4) ≤ J ^ (0.005 : ℝ) ∧ J ^ (-10 : ℝ) ≤ d := by
  have hs : (0 : ℝ) < 0.01 - 4 * ν₁ := by linarith
  have h5 := (tendsto_rpow_atTop hs).eventually_ge_atTop 5
  have h10 : Tendsto (fun J : ℝ => J ^ (-10 : ℝ)) atTop (nhds 0) := tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 2, (tendsto_rpow_atTop hν₁).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ν₂ / 20)).eventually_ge_atTop K, h5,
    h10.eventually (gt_mem_nhds hd)] with J hJ h1 h2 h3 h6
  have hJ0 : 0 < J := by linarith
  refine ⟨hJ, h1, h2, ?_, h6.le⟩
  have e1 : (4 * J ^ (2 * ν₁)) ^ 2 / 4 = 4 * J ^ (4 * ν₁) := by
    have e0 : (J ^ (2 * ν₁)) ^ 2 = J ^ (4 * ν₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; ring_nf
    rw [mul_pow, e0]; ring
  have e2 : J ^ (0.005 : ℝ) = √(J ^ (0.01 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hJ0.le]; norm_num
  rw [e1, e2]
  refine Real.sqrt_le_sqrt ?_
  have h1' : 1 ≤ J ^ (4 * ν₁) := Real.one_le_rpow (by linarith) (by positivity)
  have e3 : J ^ (0.01 : ℝ) = J ^ (0.01 - 4 * ν₁) * J ^ (4 * ν₁) := by
    rw [← Real.rpow_add hJ0]; ring_nf
  rw [e3]
  nlinarith

end QD.Rowslattice
