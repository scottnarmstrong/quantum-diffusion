module

public import QD.Defs.M8.Setup
public import QD.Defs.M9.Parameters
public import QD.Lib.BulkInterval

/-!
# Lemma 14.8: the count of steps and the exceptions

"There are `O(1 + log Θ)` steps." With `Θ = C_cnt log J_j = C_cnt M^{0.9} B^j` (`countTheta_eq`), `j log B ≤ log Θ - log C_cnt`,
so the `K ≤ j + 1` steps number at most `1 + 2 log Θ / log B` once `Θ ≥ 1/C_cnt` (`steps_le`). "The exceptions are `e^{-2Θ}`
once and `e^{-3Θ} + e^{-4Θ}` per step": their sum is at most `C_p (1 + log Θ) e^{-2Θ}`, `C_p = 3 + 4/log B` (`prob_arith`).
The observation side `n_obs` of (13.1) is between `Θ^{1.05}/2` (resp. `c_box Θ/(2 log(eM))`) and `2Θ^{1.05}`
(`nObs_bounds`).
-/

@[expose] public section

namespace QD.M9Transport

lemma countTheta_eq (Ccnt : ℝ) (M : ℕ) (B : ℝ) (j : ℕ) :
    countTheta Ccnt (lengthJ M B j) = Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * B ^ j) := by
  rw [countTheta, QD.Lib.BulkInterval.lengthJ_eq_exp, Real.log_exp]
  rfl

/-- `j log B ≤ log Θ - log C_cnt`. -/
lemma level_le_log {Ccnt B : ℝ} (hCcnt : 0 < Ccnt) (hB : 1 < B) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    (j : ℝ) * Real.log B ≤ Real.log (countTheta Ccnt (lengthJ M B j)) - Real.log Ccnt := by
  rw [countTheta_eq]
  have hm : (1 : ℝ) ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hBj : 0 < B ^ j := pow_pos (by linarith) j
  rw [Real.log_mul hCcnt.ne' (by positivity), Real.log_mul (by positivity) hBj.ne', Real.log_pow]
  have := Real.log_nonneg hm
  linarith

/-- **The number of steps**: `K ≤ j + 1 ≤ 1 + 2 log Θ / log B` once `Θ ≥ 1` and `Θ ≥ 1/C_cnt`. -/
lemma steps_le {Ccnt B : ℝ} (hCcnt : 0 < Ccnt) (hB : 1 < B) {M : ℕ} (hM : 1 ≤ M) (j K : ℕ) (hK : K ≤ j + 1)
    (hΘ : Ccnt⁻¹ ≤ countTheta Ccnt (lengthJ M B j)) :
    (K : ℝ) ≤ 1 + 2 * Real.log (countTheta Ccnt (lengthJ M B j)) / Real.log B := by
  have hj := level_le_log hCcnt hB hM j
  have hlB : 0 < Real.log B := Real.log_pos hB
  have hΘ0 : 0 < countTheta Ccnt (lengthJ M B j) := lt_of_lt_of_le (inv_pos.2 hCcnt) hΘ
  have hlc : -Real.log Ccnt ≤ Real.log (countTheta Ccnt (lengthJ M B j)) := by
    rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hCcnt) hΘ
  have hK' : (K : ℝ) ≤ j + 1 := by exact_mod_cast hK
  have : (j : ℝ) ≤ 2 * Real.log (countTheta Ccnt (lengthJ M B j)) / Real.log B := by
    rw [le_div_iff₀ hlB]; linarith
  linarith

/-- **The sum of the exceptions** (proof of Lemma 14.8). -/
lemma prob_arith {Θ B : ℝ} (hB : 1 < B) (hΘ : 1 ≤ Θ) {K : ℕ} (hK : (K : ℝ) ≤ 1 + 2 * Real.log Θ / Real.log B) :
    Real.exp (-(2 * Θ)) + K * (Real.exp (-4 * Θ) + Real.exp (-3 * Θ)) ≤
      (3 + 4 / Real.log B) * (1 + Real.log Θ) * Real.exp (-2 * Θ) := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  have hl : 0 ≤ Real.log Θ := Real.log_nonneg hΘ
  have h4 : Real.exp (-4 * Θ) ≤ Real.exp (-2 * Θ) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-3 * Θ) ≤ Real.exp (-2 * Θ) := Real.exp_le_exp.2 (by linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e2 : Real.exp (-(2 * Θ)) = Real.exp (-2 * Θ) := by ring_nf
  have hcoef : 1 + 2 * (K : ℝ) ≤ (3 + 4 / Real.log B) * (1 + Real.log Θ) := by
    have e : 2 * Real.log Θ / Real.log B * 2 = 4 / Real.log B * Real.log Θ := by ring
    have : 0 ≤ 4 / Real.log B := by positivity
    nlinarith
  have hE := Real.exp_pos (-2 * Θ)
  calc Real.exp (-(2 * Θ)) + K * (Real.exp (-4 * Θ) + Real.exp (-3 * Θ))
      ≤ Real.exp (-2 * Θ) + K * (Real.exp (-2 * Θ) + Real.exp (-2 * Θ)) := by rw [e2]; gcongr
    _ = (1 + 2 * K) * Real.exp (-2 * Θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hE.le

/-- `k ⌊y/k⌋ ≥ y - k`. -/
lemma mul_floor_div_ge {y : ℝ} {k : ℕ} (hk : 0 < k) : y - k ≤ (k : ℝ) * ⌊y / k⌋₊ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Nat.lt_floor_add_one (y / k)
  rw [div_lt_iff₀ hk'] at h
  nlinarith

/-- **The observation side** in the first case of (13.1): `Θ^{1.05}/2 ≤ n_obs ≤ Θ^{1.05}` for `Θ ≥ 4`. -/
lemma nObs_small {M : ℕ} {Θ cbox : ℝ} (hΘ : 4 ≤ Θ) (hs : M8.IsSmallOrbitalCase M Θ) :
    Θ ^ (1.05 : ℝ) / 2 ≤ (M8.nObs M Θ cbox : ℝ) ∧ (M8.nObs M Θ cbox : ℝ) ≤ Θ ^ (1.05 : ℝ) := by
  have hΘ0 : 0 ≤ Θ := by linarith
  have hk1 : 1 ≤ M8.cellSide Θ := by
    unfold M8.cellSide
    refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hkle : (M8.cellSide Θ : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hy : 0 ≤ Θ ^ (1.05 : ℝ) := by positivity
  have hq : Θ ^ (1 / 4 : ℝ) ≤ Θ ^ (1.05 : ℝ) / 2 := by
    have e : Θ ^ (1.05 : ℝ) = Θ ^ (1 / 4 : ℝ) * Θ ^ (0.8 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h2 : (2 : ℝ) ≤ Θ ^ (0.8 : ℝ) := by
      have : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ Θ ^ (0.8 : ℝ) :=
        (Real.rpow_le_rpow (by norm_num) hΘ (by norm_num)).trans' (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num))
      have e4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    rw [e]
    have := Real.rpow_nonneg hΘ0 (1 / 4 : ℝ)
    nlinarith
  unfold M8.nObs
  simp only [hs, ite_true]
  push_cast
  refine ⟨?_, ?_⟩
  · have := mul_floor_div_ge (y := Θ ^ (1.05 : ℝ)) (by omega : 0 < M8.cellSide Θ)
    linarith
  · have hk' : (0 : ℝ) < M8.cellSide Θ := by exact_mod_cast hk1
    calc (M8.cellSide Θ : ℝ) * ⌊Θ ^ (1.05 : ℝ) / M8.cellSide Θ⌋₊ ≤ M8.cellSide Θ * (Θ ^ (1.05 : ℝ) / M8.cellSide Θ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hk'.le
      _ = Θ ^ (1.05 : ℝ) := by field_simp

/-- **The observation side** in the second case: `c_box Θ/(2 log(eM)) ≤ n_obs ≤ c_box Θ`, when `c_box Θ ≥ log(eM)`. -/
lemma nObs_large {M : ℕ} {Θ cbox : ℝ} (hM : 1 ≤ M) (hcbox : 0 < cbox) (hs : ¬ M8.IsSmallOrbitalCase M Θ)
    (hΘ : Real.log (Real.exp 1 * M) ≤ cbox * Θ) :
    cbox * Θ / (2 * Real.log (Real.exp 1 * M)) ≤ (M8.nObs M Θ cbox : ℝ) ∧ (M8.nObs M Θ cbox : ℝ) ≤ cbox * Θ := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 1 ≤ Real.log (Real.exp 1 * M) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have := Real.log_nonneg hM'
    linarith
  have hy : 1 ≤ cbox * Θ / Real.log (Real.exp 1 * M) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold M8.nObs
  simp only [hs, ite_false]
  refine ⟨?_, ?_⟩
  · have h := Nat.lt_floor_add_one (cbox * Θ / Real.log (Real.exp 1 * M))
    have e : cbox * Θ / (2 * Real.log (Real.exp 1 * M)) = cbox * Θ / Real.log (Real.exp 1 * M) / 2 := by
      field_simp
    have h1 : (1 : ℝ) ≤ ⌊cbox * Θ / Real.log (Real.exp 1 * M)⌋₊ := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
    rw [e]
    linarith
  · refine (Nat.floor_le (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

end QD.M9Transport
