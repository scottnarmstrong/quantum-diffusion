module

public import QD.Proofs.M8Distances.Step3KCorr
public import QD.Defs.M3.Data

/-!
# Lemma 13.8, Step 3: the exponent numerics of Step 3

With `R = ℓ_in^{10^{-16}}` (`M8.radius`), `υ = ℓ_in^{-0.04}`:
* `incrementBound_le` ((13.20) ): `CR^{2000}(√(wυ) + υ) ≤ ℓ_in^{-0.018}` at `w = ℓ_in^{0.001}`, for `ℓ_in` large;
* `blockIncrement_le`: `CR^{200}υ(1 + ℓ_in^{0.0005}) ≤ ℓ_in^{-0.02}/(2K_corr)` (the block bound of `CIntervalBound`;
  `ℓ_in^{0.0005} = √(w/M)` at `w = Mℓ_in^{0.001}`), for `ℓ_in` large depending on `C, C_vol`.
Tools: `radius_pow_le` (`R^k ≤ ℓ_in^{10^{-4}}` for `k ≤ 10^{12}`), `const_mul_rpow_le` (`Cℓ^a ≤ ℓ^b` for `a < b`, `ℓ` large).
-/

@[expose] public section

namespace QD.M8Distances

/-- `R^k ≤ ℓ_in^{10^{-4}}` for `k ≤ 10^{12}` and `ℓ_in ≥ 1`. -/
lemma radius_pow_le {L : ℝ} (hL : 1 ≤ L) {k : ℕ} (hk : k ≤ 10 ^ 12) : M8.radius L ^ k ≤ L ^ (0.0001 : ℝ) := by
  rw [M8.radius, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  have hk' : (k : ℝ) ≤ 10 ^ 12 := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ (-16 : ℤ) := by positivity
  calc (10 : ℝ) ^ (-16 : ℤ) * k ≤ (10 : ℝ) ^ (-16 : ℤ) * 10 ^ 12 := mul_le_mul_of_nonneg_left hk' h0
    _ = 0.0001 := by norm_num

/-- `Cℓ^a ≤ ℓ^b` for `a < b` and `ℓ ≥ L₀(C, a, b)`. -/
lemma const_mul_rpow_le {C a b : ℝ} (hC : 0 ≤ C) (hab : a < b) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ a ≤ L ^ b := by
  refine ⟨max 1 (C ^ (b - a)⁻¹), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hd : 0 < b - a := sub_pos.2 hab
  have hCL : C ≤ L ^ (b - a) := by
    have h1 : (C ^ (b - a)⁻¹) ^ (b - a) ≤ L ^ (b - a) :=
      Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) hd.le
    rwa [← Real.rpow_mul hC, inv_mul_cancel₀ hd.ne', Real.rpow_one] at h1
  calc C * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hCL (by positivity)
    _ = L ^ b := by rw [← Real.rpow_add hL0]; ring_nf

/-- **(13.20)** (proof of Lemma 13.8): `CR^{2000}(√(wυ) + υ) ≤ ℓ_in^{-0.018}` at `w = ℓ_in^{0.001}`, `υ = ℓ_in^{-0.04}`.
-/
lemma incrementBound_le {C : ℝ} (hC : 0 ≤ C) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      M3.incrementBound C (M8.radius L) (L ^ (0.001 : ℝ)) (L ^ (-0.04 : ℝ)) ≤ L ^ (-0.018 : ℝ) := by
  obtain ⟨L₀, hL₀, h⟩ := const_mul_rpow_le (C := 2 * C) (a := -0.0194) (b := -0.018) (by positivity) (by norm_num)
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hsq : √(L ^ (0.001 : ℝ) * L ^ (-0.04 : ℝ)) = L ^ (-0.0195 : ℝ) := by
    rw [← Real.rpow_add hL0, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    norm_num
  have hυ : L ^ (-0.04 : ℝ) ≤ L ^ (-0.0195 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hR := radius_pow_le hL1 (k := 2000) (by norm_num)
  have e : L ^ (0.0001 : ℝ) * L ^ (-0.0195 : ℝ) = L ^ (-0.0194 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  unfold M3.incrementBound
  rw [hsq]
  calc C * M8.radius L ^ 2000 * (L ^ (-0.0195 : ℝ) + L ^ (-0.04 : ℝ))
      ≤ C * L ^ (0.0001 : ℝ) * (2 * L ^ (-0.0195 : ℝ)) := by gcongr; linarith
    _ = 2 * C * (L ^ (0.0001 : ℝ) * L ^ (-0.0195 : ℝ)) := by ring
    _ = 2 * C * L ^ (-0.0194 : ℝ) := by rw [e]
    _ ≤ L ^ (-0.018 : ℝ) := h L hL

/-- **The block change per interval** (proof of Lemma 13.8): `CR^{200}υ(1 + ℓ_in^{0.0005}) ≤ ℓ_in^{-0.02}/(2K_corr)` for `ℓ_in`
large depending
on `C, C_vol`, when `1 ≤ ℓ`, `ℓ² ≤ ℓ_in^{C_vol}`. -/
lemma blockIncrement_le {C Cvol : ℝ} (hC : 0 ≤ C) (hCvol : 0 ≤ Cvol) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ℓ : ℝ, L₀ ≤ L → 1 ≤ ℓ → ℓ ^ 2 ≤ L ^ Cvol →
      C * M8.radius L ^ 200 * L ^ (-0.04 : ℝ) * (1 + L ^ (0.0005 : ℝ)) ≤ L ^ (-0.02 : ℝ) / (2 * kCorr ℓ L) := by
  obtain ⟨L₀, hL₀, h⟩ := rpow_absorb_kCorr (C := 4 * C) (a := 0.0394) (b := 0.02) (by positivity) hCvol (by norm_num)
  refine ⟨L₀, hL₀, fun L ℓ hL hℓ hsq => ?_⟩
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hL0 : 0 < L := by linarith
  have hR := radius_pow_le hL1 (k := 200) (by norm_num)
  have h1 : 1 ≤ L ^ (0.0005 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have e : L ^ (0.0001 : ℝ) * L ^ (-0.04 : ℝ) * L ^ (0.0005 : ℝ) = L ^ (-(0.0394 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num
  have hK : (0 : ℝ) < kCorr ℓ L := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hL1
  have h2 := h L ℓ hL hℓ hsq
  calc C * M8.radius L ^ 200 * L ^ (-0.04 : ℝ) * (1 + L ^ (0.0005 : ℝ))
      ≤ C * L ^ (0.0001 : ℝ) * L ^ (-0.04 : ℝ) * (2 * L ^ (0.0005 : ℝ)) := by gcongr; linarith
    _ = 4 * C * L ^ (-(0.0394 : ℝ)) / 2 := by rw [← e]; ring
    _ ≤ L ^ (-(0.02 : ℝ)) / kCorr ℓ L / 2 := by gcongr
    _ = L ^ (-0.02 : ℝ) / (2 * kCorr ℓ L) := by rw [div_div, mul_comm]

end QD.M8Distances
