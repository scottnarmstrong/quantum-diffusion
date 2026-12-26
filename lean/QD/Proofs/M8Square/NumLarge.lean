module

public import QD.Proofs.M8Square.Hyp
public import QD.Lib.M8Shared
public import QD.Lib.LengthLarge

/-!
# Lemma 13.10, item (8): the numerical conditions on a large `ℓ_in`

`LargeL K C_vol L`: the conditions on `ℓ_in = L` that the numbers of `NumHyp` need, for constants `K` (of
`drift_live` and the energy margin) and `C_vol` fixed before `M`; `eventually_largeL`: they hold for all large `L`
(powers beat logarithms, `R = L^{10^{-16}}`). `num_claim` takes `M` so large that `ℓ_in ≥ M^{9·10^{-10}}` is beyond
the threshold.
-/

@[expose] public section

open Filter Asymptotics QD.Lib.M8Shared

namespace QD.M8Square

open QD.Lib.M8SquareShared

/-- The exponent `10^{-16}` of `R = ℓ_in^{10^{-16}}`. -/
noncomputable abbrev rExp : ℝ := (10 : ℝ) ^ (-16 : ℤ)

/-- **The numerical conditions on `ℓ_in = L`.** -/
structure LargeL (K : DriftConsts) (Cvol L : ℝ) : Prop where
  h28 : 28 ≤ L
  hL₀ : K.L₀ ≤ L
  hCf : K.Cf ≤ L
  hR2 : 2 * L ^ rExp ≤ L
  hA : 1024 / (4 - K.A' ^ 2) ≤ L
  hR : 2 ≤ L ^ rExp
  hlog : Cvol * Real.log L ≤ L ^ rExp
  hθ : L ^ (-0.01 : ℝ) ≤ ((L ^ rExp) ^ 2)⁻¹ / 10
  hβ : (4 * K.CU + 2 * K.CV) * L ^ (154 * rExp - 0.04) ≤ 1 / 16
  hβt : (1 + 5 * K.Cf) * ((4 * K.CU + 2 * K.CV) * L ^ (154 * rExp - 0.04)) * (Cvol * Real.log L + 1) ≤ 1 / 4
  hε : (8 * Cvol * Real.log L + 9) * ((1 + K.Cf⁻¹) * L ^ (-800 : ℝ)) ≤ 1 / 4

lemma ev_mul_rpow_neg_le (c : ℝ) {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, c * L ^ (-y) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop hy).const_mul c
  rw [mul_zero] at h
  exact h.eventually (Iic_mem_nhds hε)

/-- `a L^{-y}(C log L + 1) ≤ ε` for large `L`. -/
lemma ev_log_mul_le (a C : ℝ) (ha : 0 ≤ a) {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, a * L ^ (-y) * (C * Real.log L + 1) ≤ ε := by
  filter_upwards [QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow C (half_pos hy),
    ev_mul_rpow_neg_le (2 * a) (half_pos hy) hε, eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
  have hL0 : 0 < L := by linarith
  have hy1 : 1 ≤ L ^ (y / 2) := Real.one_le_rpow hL (by linarith)
  have hs : C * Real.log L + 1 ≤ 2 * L ^ (y / 2) := by linarith
  have e : L ^ (-y) * L ^ (y / 2) = L ^ (-(y / 2)) := by rw [← Real.rpow_add hL0]; ring_nf
  have h0 : 0 ≤ a * L ^ (-y) := mul_nonneg ha (Real.rpow_nonneg hL0.le _)
  calc a * L ^ (-y) * (C * Real.log L + 1) ≤ a * L ^ (-y) * (2 * L ^ (y / 2)) := mul_le_mul_of_nonneg_left hs h0
    _ = 2 * a * (L ^ (-y) * L ^ (y / 2)) := by ring
    _ = 2 * a * L ^ (-(y / 2)) := by rw [e]
    _ ≤ ε := h2

lemma exp_neg_pos : 0 < 0.04 - 154 * rExp := by unfold rExp; norm_num

/-- **The conditions hold for all large `L`.** -/
lemma eventually_largeL (K : DriftConsts) (Cvol : ℝ) (hCU : 0 < K.CU) (hCV : 0 < K.CV) (hCf : 0 < K.Cf) :
    ∀ᶠ L : ℝ in atTop, LargeL K Cvol L := by
  have hr1 : 0 < 1 - rExp := by unfold rExp; norm_num
  have hc : 0 ≤ 4 * K.CU + 2 * K.CV := by positivity
  have h2 := (tendsto_rpow_atTop hr1).eventually_ge_atTop 2
  have hβ := ev_mul_rpow_neg_le (4 * K.CU + 2 * K.CV) exp_neg_pos (by norm_num : (0 : ℝ) < 1 / 16)
  have hβt := ev_log_mul_le ((1 + 5 * K.Cf) * (4 * K.CU + 2 * K.CV)) Cvol (by positivity) exp_neg_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hε := ev_log_mul_le (9 * (1 + K.Cf⁻¹)) (8 / 9 * Cvol) (by positivity) (by norm_num : (0 : ℝ) < 800)
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop (28 : ℝ), eventually_ge_atTop K.L₀, eventually_ge_atTop K.Cf,
    eventually_ge_atTop (1024 / (4 - K.A' ^ 2)), large_length Cvol, h2, hβ, hβt, hε] with
    L h28 hL₀ hLC hA hlarge h2 hβ hβt hε
  obtain ⟨-, hR, hlog, hθ⟩ := hlarge
  have hL0 : 0 < L := by linarith
  have e : 154 * rExp - 0.04 = -(0.04 - 154 * rExp) := by ring
  refine ⟨h28, hL₀, hLC, ?_, hA, hR, hlog, hθ, by rw [e]; exact hβ, ?_, ?_⟩
  · have e1 : L ^ (1 - rExp) * L ^ rExp = L := by rw [← Real.rpow_add hL0]; simp
    have : 0 ≤ L ^ rExp := Real.rpow_nonneg hL0.le _
    nlinarith
  · rw [e]
    calc (1 + 5 * K.Cf) * ((4 * K.CU + 2 * K.CV) * L ^ (-(0.04 - 154 * rExp))) * (Cvol * Real.log L + 1) =
        (1 + 5 * K.Cf) * (4 * K.CU + 2 * K.CV) * L ^ (-(0.04 - 154 * rExp)) * (Cvol * Real.log L + 1) := by ring
      _ ≤ 1 / 4 := hβt
  · calc (8 * Cvol * Real.log L + 9) * ((1 + K.Cf⁻¹) * L ^ (-800 : ℝ)) =
        9 * (1 + K.Cf⁻¹) * L ^ (-(800 : ℝ)) * (8 / 9 * Cvol * Real.log L + 1) := by ring
      _ ≤ 1 / 4 := hε

end QD.M8Square
