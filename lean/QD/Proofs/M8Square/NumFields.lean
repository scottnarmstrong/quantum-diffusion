module

public import QD.Proofs.M8Square.NumHeights
public import QD.Proofs.M8Square.GridSet
public import QD.Proofs.M8Square.JumpReached
public import QD.Lib.CubeBox

/-!
# Lemma 13.10, item (8): the fields of `NumHyp`

`numHyp_of`: every field of `NumHyp d K` from `DetHyp d`, the facts of `drift_live` and of the energy margin, `LargeL`
at `ℓ_in`, `ℓ_in ≤ n_obs` and the two conditions on `μ`. The orders `Θ + ℓ² + n³ + M² ≤ ℓ_in^{C_vol}` give
`2 log ℓ ≤ C_vol log ℓ_in` and `log(n + M) ≤ C_vol log ℓ_in ≤ R`; the counts `j_fin`, `log₂⌈ℓ⌉` are `O(C_vol log ℓ_in)`
(`jFin_facts`, `le_of_two_pow_le`), so the rates `β_tot` and the jump terms `(2K+1)ε` are at most `1/4` each.
-/

@[expose] public section

open QD.Lib.M8Shared

namespace QD.M8Square

open QD.Lib.M8SquareShared

variable {d : Det} {K : DriftConsts}

lemma ell_sq_le (hD : DetHyp d) : d.ℓ ^ 2 ≤ d.ℓin ^ d.Cvol := by
  have h := hD.hord.1
  have hΘ : 0 ≤ d.Θ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hD.hsetup.2.2.2.1
  have : (0 : ℝ) ≤ (M8.sideLength d.ℓ : ℝ) ^ 3 + (d.M : ℝ) ^ 2 := by positivity
  linarith

lemma side_add_le (hD : DetHyp d) : (M8.sideLength d.ℓ : ℝ) + d.M ≤ d.ℓin ^ d.Cvol := by
  have h := hD.hord.1
  have hΘ : 0 ≤ d.Θ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hD.hsetup.2.2.2.1
  have h1 : (M8.sideLength d.ℓ : ℝ) ≤ (M8.sideLength d.ℓ : ℝ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) _
  have h2 : (d.M : ℝ) ≤ (d.M : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) _
  have : (0 : ℝ) ≤ d.ℓ ^ 2 := sq_nonneg _
  linarith

lemma log_ell_le (hD : DetHyp d) (hL : 1 ≤ d.ℓin) (hℓ : 1 ≤ d.ℓ) :
    2 * Real.log d.ℓ ≤ d.Cvol * Real.log d.ℓin := by
  have h := Real.log_le_log (by positivity) (ell_sq_le hD)
  rw [Real.log_pow, Real.log_rpow (by linarith)] at h
  push_cast at h
  linarith

lemma jfin_le (hD : DetHyp d) (hL : 1 ≤ d.ℓin) (hℓ : 1 ≤ d.ℓ) :
    (d.jfin : ℝ) ≤ 2 * d.Cvol * Real.log d.ℓin + 1 :=
  (jFin_facts hL hD.hCvol.le (by linarith) (ell_sq_le hD)).1

lemma gridK_real_le (hD : DetHyp d) (hL : 1 ≤ d.ℓin) (hℓ : 2 ≤ d.ℓ) :
    (2 * gridK d + 1 : ℝ) ≤ 8 * d.Cvol * Real.log d.ℓin + 9 := by
  have hℓ0 : 0 < d.ℓ := by linarith
  have hc : ⌈d.ℓ⌉₊ ≠ 0 := (Nat.ceil_pos.2 hℓ0).ne'
  have h2 : ((2 ^ Nat.log 2 ⌈d.ℓ⌉₊ : ℕ) : ℝ) ≤ (⌈d.ℓ⌉₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hc
  have h3 : (⌈d.ℓ⌉₊ : ℝ) ≤ d.ℓ ^ 2 := by
    have := Nat.ceil_lt_add_one hℓ0.le
    nlinarith
  push_cast at h2
  have hk := le_of_two_pow_le (by linarith) ((h2.trans h3).trans (ell_sq_le hD))
  have hj := jfin_le hD hL (by linarith)
  have hK : (gridK d : ℝ) ≤ Nat.log 2 ⌈d.ℓ⌉₊ + d.jfin + 3 := by exact_mod_cast gridK_le hL
  linarith

lemma beta0_le (hCU : 0 < K.CU) (hCV : 0 < K.CV) (hL : 1 ≤ d.ℓin) :
    beta0 d K ≤ (4 * K.CU + 2 * K.CV) * d.ℓin ^ (154 * rExp - 0.04) := by
  have hL0 : 0 < d.ℓin := by linarith
  set R := M8.radius d.ℓin with hR
  have hR1 : 1 ≤ R := Real.one_le_rpow hL (by positivity)
  have e : d.ℓin ^ (154 * rExp - 0.04) = R ^ 154 * d.ℓin ^ (-(4 / 100 : ℝ)) := by
    rw [hR, M8.radius, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    norm_num
  have h1 : R ^ 151 ≤ R ^ 154 := pow_le_pow_right₀ hR1 (by norm_num)
  have h2 : R ^ 8 ≤ R ^ 154 := pow_le_pow_right₀ hR1 (by norm_num)
  have hυ : 0 ≤ d.ℓin ^ (-(4 / 100 : ℝ)) := Real.rpow_nonneg hL0.le _
  rw [e, beta0, ← hR]
  have : 4 * K.CU * R ^ 151 + K.CV * R ^ 154 + K.CV * R ^ 8 ≤ (4 * K.CU + 2 * K.CV) * R ^ 154 := by nlinarith
  nlinarith

lemma kappa_le (hD : DetHyp d) (hCf : 0 < K.Cf) (hCU : 0 < K.CU) (hCV : 0 < K.CV) (hl : LargeL K d.Cvol d.ℓin)
    (hℓ : d.ℓin ≤ d.ℓ) : βtotF d K + (2 * gridK d + 1) * εF d K ≤ 1 / 2 := by
  have hL : 1 ≤ d.ℓin := by linarith [hl.h28]
  have hL0 : 0 < d.ℓin := by linarith
  have hb := beta0_le (d := d) hCU hCV hL
  have hb0 : 0 ≤ beta0 d K := by
    unfold beta0
    have : 0 ≤ M8.radius d.ℓin := Real.rpow_nonneg hL0.le _
    have : 0 ≤ d.ℓin ^ (-(4 / 100 : ℝ)) := Real.rpow_nonneg hL0.le _
    positivity
  have hlog := log_ell_le hD hL (by linarith)
  have hlog0 : 0 ≤ Real.log d.ℓ := Real.log_nonneg (by linarith)
  have h1 : βtotF d K ≤ (1 + 5 * K.Cf) * ((4 * K.CU + 2 * K.CV) * d.ℓin ^ (154 * rExp - 0.04)) *
      (d.Cvol * Real.log d.ℓin + 1) := by
    unfold βtotF
    apply mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) (by linarith) (by positivity)
      (mul_nonneg (by positivity) (hb0.trans hb))
  have hε0 : 0 ≤ εF d K := by unfold εF; have := Real.rpow_nonneg hL0.le (-800 : ℝ); positivity
  have h2 : (2 * gridK d + 1 : ℝ) * εF d K ≤ (8 * d.Cvol * Real.log d.ℓin + 9) * εF d K :=
    mul_le_mul_of_nonneg_right (gridK_real_le hD hL (by linarith [hl.h28])) hε0
  have := hl.hβt
  have := hl.hε
  unfold εF at h2 ⊢
  linarith

/-- The fields on the observation side and the heights. -/
lemma heights_of (hL1 : 1 ≤ d.ℓin) (hℓ1 : 1 ≤ d.ℓ) (hLℓ : d.ℓin ≤ d.ℓ) (hsF1 : d.sFin < 1) (hn : d.ℓin ≤ d.nobs) :
    (∀ j ≤ d.jfin, ∀ u : ℝ, d.s₀ ≤ u → u ≤ d.sFin → heightLength (1 - u) (M8.eta d.ℓ j) ≤ M8.sideLength d.ℓ) ∧
    (∀ j ≤ d.jfin, ∀ u : ℝ, d.s₀ ≤ u → u ≤ d.sFin → d.ℓin / 2 ≤ heightLength (1 - u) (M8.eta d.ℓ j)) ∧
    (∀ j ≤ d.jfin, heightLength (1 - d.s₀) (M8.eta d.ℓ j) < d.nobs) := by
  have hη : ∀ j, 0 < M8.eta d.ℓ j := fun j => mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  have hL0 : 0 < d.ℓin := by linarith
  refine ⟨fun j _ u _ hu => height_le_side hℓ1 hu (hη j).le, fun j hj u hu hu' => ?_,
    fun j _ => (height_start_lt hL0 (hη j)).trans_le hn⟩
  exact half_le_height hL0 hu (hu'.trans_lt hsF1) (hη j).le (eta_le hL1 hLℓ hj)

end QD.M8Square
