module

public import QD.Proofs.M8Distances.MeshCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.8, Step 3: `K_corr` is at most a small power of `ℓ_in`

The number `K_corr` of correction times (§13.2) is `O(log ℓ)`: besides `s₀` and `s_fin` the correction times are
`1 - (2^iℓ_in)^{-2}` with `1 ≤ i` and `2^iℓ_in < ℓ`, so `i ≤ log₂ ℓ`. With `ℓ² ≤ ℓ_in^{C_vol}` (`M8.Orders`) this is
`O(C_vol log ℓ_in)`, hence below any fixed power `ℓ_in^ε` (times any constant) for `ℓ_in` large. This is what lets Step 3 absorb
the factor `K_corr` of `CIntervalBound` (and the Lipschitz constant `C_cont` of Proposition 5.9, fixed by `c_*, I` before
`C_vol`) into the margin of the exponents: `C_cont ℓ_in^{-0.015} ≤ ℓ_in^{-0.014}/K_corr` (`rpow_absorb_kCorr`).
* `kCorr_le_logb`: `K_corr ≤ 2 + log₂ ℓ`;
* `mul_kCorr_le_rpow`: `C K_corr ≤ ℓ_in^ε` for `ℓ_in ≥ L₀(C, C_vol, ε)` and `1 ≤ ℓ`, `ℓ² ≤ ℓ_in^{C_vol}`;
* `rpow_absorb_kCorr`: `C ℓ_in^{-a} ≤ ℓ_in^{-b}/K_corr` for `b < a`, `ℓ_in ≥ L₀(C, C_vol, a - b)`.
-/

@[expose] public section

namespace QD.M8Distances

/-- The correction times other than `s₀, s_fin` have `i ≤ log₂ ⌊ℓ⌋`. -/
lemma correctionTimes_subset {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) :
    {s : ℝ | M8.IsCorrectionTime ℓ ℓin s} ⊆ ((({M8.startTime ℓin, M8.finTime ℓ} : Finset ℝ) ∪
      (Finset.Icc 1 (Nat.log 2 ⌊ℓ⌋₊)).image fun i : ℕ => 1 - (2 ^ i * ℓin) ^ (-2 : ℝ) : Finset ℝ) : Set ℝ) := by
  rintro s (h | ⟨i, hi1, hi, rfl⟩ | h)
  · simp [h]
  · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨hi1, ?_⟩, rfl⟩))
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ i * ℓin := le_mul_of_one_le_right (by positivity) hℓin
    have h3 : 2 ^ i ≤ ⌊ℓ⌋₊ := Nat.le_floor (by exact_mod_cast (h2.trans hi.le))
    exact Nat.le_log_of_pow_le (by norm_num) h3
  · simp [h]

/-- `K_corr ≤ 2 + log₂ ℓ` for `ℓ_in ≥ 1`, `ℓ ≥ 1`. -/
lemma kCorr_le_logb {ℓ ℓin : ℝ} (hℓin : 1 ≤ ℓin) (hℓ : 1 ≤ ℓ) : (kCorr ℓ ℓin : ℝ) ≤ 2 + Real.logb 2 ℓ := by
  have hcard : kCorr ℓ ℓin ≤ 2 + Nat.log 2 ⌊ℓ⌋₊ := by
    unfold kCorr
    refine (Set.ncard_le_ncard (correctionTimes_subset hℓin) (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_two) (Finset.card_image_le.trans ?_))
    simp
  have h0 : ⌊ℓ⌋₊ ≠ 0 := (Nat.floor_pos.2 hℓ).ne'
  have hpow : ((2 : ℝ) ^ (Nat.log 2 ⌊ℓ⌋₊ : ℝ)) ≤ ℓ := by
    rw [Real.rpow_natCast]
    exact (by exact_mod_cast Nat.pow_log_le_self 2 h0 : ((2 : ℕ) : ℝ) ^ Nat.log 2 ⌊ℓ⌋₊ ≤ ⌊ℓ⌋₊).trans
      (Nat.floor_le (by linarith))
  have hlog : (Nat.log 2 ⌊ℓ⌋₊ : ℝ) ≤ Real.logb 2 ℓ :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).2 hpow
  calc (kCorr ℓ ℓin : ℝ) ≤ ((2 + Nat.log 2 ⌊ℓ⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 + Real.logb 2 ℓ := by push_cast; linarith

/-- `log₂ ℓ ≤ (C_vol/(2 log 2)) log ℓ_in` from `ℓ² ≤ ℓ_in^{C_vol}`. -/
lemma logb_le_of_sq_le {ℓ ℓin Cvol : ℝ} (hℓin : 1 ≤ ℓin) (hℓ : 1 ≤ ℓ) (h : ℓ ^ 2 ≤ ℓin ^ Cvol) :
    Real.logb 2 ℓ ≤ Cvol / (2 * Real.log 2) * Real.log ℓin := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 2 * Real.log ℓ ≤ Cvol * Real.log ℓin := by
    have := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Real.log_rpow (by linarith)] at this
  rw [Real.logb, div_le_iff₀ hl2]
  have e : Cvol / (2 * Real.log 2) * Real.log ℓin * Real.log 2 = Cvol * Real.log ℓin / 2 := by
    field_simp
  rw [e]
  linarith

/-- **`C K_corr ≤ ℓ_in^ε` for `ℓ_in` large** (depending on `C, C_vol, ε` only), when `1 ≤ ℓ` and `ℓ² ≤ ℓ_in^{C_vol}`. -/
lemma mul_kCorr_le_rpow {C Cvol ε : ℝ} (hC : 0 ≤ C) (hCvol : 0 ≤ Cvol) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol → C * kCorr ℓ ℓin ≤ ℓin ^ ε := by
  set A := Cvol / (2 * Real.log 2) with hA
  have hA0 : 0 ≤ A := div_nonneg hCvol (by positivity)
  set B := C * (2 + A * (2 / ε)) with hB
  have hB0 : 0 ≤ B := mul_nonneg hC (by positivity)
  refine ⟨max 1 (B ^ (2 / ε)), le_max_left _ _, fun ℓin ℓ hL hℓ hsq => ?_⟩
  have hℓin : 1 ≤ ℓin := (le_max_left _ _).trans hL
  have hℓin0 : 0 < ℓin := by linarith
  have hq : 1 ≤ ℓin ^ (ε / 2) := Real.one_le_rpow hℓin (by positivity)
  have hlog : Real.log ℓin ≤ ℓin ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hℓin0.le (by positivity)
  have hBq : B ≤ ℓin ^ (ε / 2) := by
    have h1 : (B ^ (2 / ε)) ^ (ε / 2) ≤ ℓin ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL) (by positivity)
    rwa [← Real.rpow_mul hB0, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at h1
  have hk : (kCorr ℓ ℓin : ℝ) ≤ (2 + A * (2 / ε)) * ℓin ^ (ε / 2) := by
    have h1 := kCorr_le_logb hℓin hℓ
    have h1' := logb_le_of_sq_le hℓin hℓ hsq
    have h2 : A * Real.log ℓin ≤ A * (2 / ε) * ℓin ^ (ε / 2) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hlog.trans_eq ?_) hA0
      field_simp
    nlinarith
  have e : ℓin ^ ε = ℓin ^ (ε / 2) * ℓin ^ (ε / 2) := by
    rw [← Real.rpow_add hℓin0]
    ring_nf
  calc C * kCorr ℓ ℓin ≤ C * ((2 + A * (2 / ε)) * ℓin ^ (ε / 2)) := mul_le_mul_of_nonneg_left hk hC
    _ = B * ℓin ^ (ε / 2) := by rw [hB]; ring
    _ ≤ ℓin ^ (ε / 2) * ℓin ^ (ε / 2) := mul_le_mul_of_nonneg_right hBq (by positivity)
    _ = ℓin ^ ε := e.symm

/-- **Absorbing `C` and `K_corr` into the exponent margin**: for `b < a`, `C ℓ_in^{-a} ≤ ℓ_in^{-b}/K_corr` for `ℓ_in` large. With
`C = C_cont`, `a = 0.015`, `b = 0.014` this is the continuation to far horizons (proof of Lemma 13.8). -/
lemma rpow_absorb_kCorr {C Cvol a b : ℝ} (hC : 0 ≤ C) (hCvol : 0 ≤ Cvol) (hab : b < a) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ ℓin ℓ : ℝ, L₀ ≤ ℓin → 1 ≤ ℓ → ℓ ^ 2 ≤ ℓin ^ Cvol →
      C * ℓin ^ (-a) ≤ ℓin ^ (-b) / kCorr ℓ ℓin := by
  obtain ⟨L₀, hL₀, h⟩ := mul_kCorr_le_rpow hC hCvol (sub_pos.2 hab)
  refine ⟨L₀, hL₀, fun ℓin ℓ hL hℓ hsq => ?_⟩
  have hℓin : 1 ≤ ℓin := hL₀.trans hL
  have hℓin0 : 0 < ℓin := by linarith
  have hK : (0 : ℝ) < kCorr ℓ ℓin := by exact_mod_cast one_le_kCorr (ℓ := ℓ) hℓin
  rw [le_div_iff₀ hK]
  have e : ℓin ^ (-b) = ℓin ^ (a - b) * ℓin ^ (-a) := by
    rw [← Real.rpow_add hℓin0]
    ring_nf
  calc C * ℓin ^ (-a) * kCorr ℓ ℓin = C * kCorr ℓ ℓin * ℓin ^ (-a) := by ring
    _ ≤ ℓin ^ (a - b) * ℓin ^ (-a) := mul_le_mul_of_nonneg_right (h ℓin ℓ hL hℓ hsq) (by positivity)
    _ = ℓin ^ (-b) := e.symm

end QD.M8Distances
