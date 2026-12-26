module

public import QD.Proofs.M8Tail.RowLarge
public import QD.Lib.M8Shared

/-!
# The constants of `row_bound` for a large inner length (§13.1, proof of Lemma 13.9), plan item (P4)

`eventually_final`: all the largeness conditions on `L = ℓ_in` used by `row_bound` hold for large `L` (`eventually_row`,
`QD.Lib.M8Shared.large_length`, `L ≥ L₀, 28, 4K' + 1`). `const_facts`: the side conditions of `reached_stretch_live` and
`live_rates` that follow from them (`1/2 ≤ s₀`, `(1 - s₀)K' ≤ 1/4`, `1 ≤ R`, `R + L^{-0.01} ≤ R²`,
`L^{-0.01} ≤ R⁻¹ - R⁻²`, `L^{-0.01} ≤ R⁻²/6`).
-/

@[expose] public section

open Filter

namespace QD.M8Tail

/-- **The largeness conditions of `row_bound`.** -/
theorem eventually_final {Cvol : ℝ} (hCvol : 0 ≤ Cvol) (C K L₀ K' : ℝ) : ∀ᶠ L : ℝ in atTop,
    (1 ≤ L ∧ 4 * (2 * Cvol * Real.log L + 4) * (2 * C + 4) ≤ L ^ (0.003 : ℝ) ∧ 8 * C ≤ L ^ (9 / 10000 : ℝ) ∧
      4 * (2 * Cvol * Real.log L + 4) * L ^ Cvol * Real.exp (-(L ^ (1 / 1000 : ℝ))) ≤ L ^ (-K)) ∧
    (2 ≤ L ∧ 2 ≤ M8.radius L ∧ Cvol * Real.log L ≤ M8.radius L ∧ L ^ (-0.01 : ℝ) ≤ (M8.radius L ^ 2)⁻¹ / 10) ∧
    L₀ ≤ L ∧ 28 ≤ L ∧ 4 * K' + 1 ≤ L :=
  (eventually_row hCvol C K).and ((QD.Lib.M8Shared.large_length Cvol).and
    ((eventually_ge_atTop L₀).and ((eventually_ge_atTop 28).and (eventually_ge_atTop _))))

/-- **The side conditions that follow from a large `L`.** -/
lemma const_facts {L K' : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ M8.radius L) (hb : L ^ (-0.01 : ℝ) ≤ (M8.radius L ^ 2)⁻¹ / 10)
    (hLK : 4 * K' + 1 ≤ L) :
    1 / 2 ≤ M8.startTime L ∧ (1 - M8.startTime L) * K' ≤ 1 / 4 ∧ 1 ≤ M8.radius L ∧
      M8.radius L + L ^ (-0.01 : ℝ) ≤ M8.radius L ^ 2 ∧ L ^ (-0.01 : ℝ) ≤ (M8.radius L)⁻¹ - (M8.radius L ^ 2)⁻¹ ∧
      L ^ (-0.01 : ℝ) ≤ (M8.radius L ^ 2)⁻¹ / 6 ∧ 0 ≤ M8.startTime L := by
  have hL0 : 0 < L := by linarith
  have e : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
  have hs : 1 - M8.startTime L = (L ^ 2)⁻¹ := by rw [M8.startTime, e]; ring
  have hL2 : 0 < L ^ 2 := by positivity
  set R := M8.radius L
  have hR2 : 0 < (R ^ 2)⁻¹ := by positivity
  have hb0 : 0 ≤ L ^ (-0.01 : ℝ) := Real.rpow_nonneg hL0.le _
  have hb1 : L ^ (-0.01 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hinv : (L ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ hL2 (by norm_num)]
    nlinarith
  have hRi : R⁻¹ = R * (R ^ 2)⁻¹ := by
    have : R ≠ 0 := by linarith
    field_simp
  refine ⟨by linarith, ?_, by linarith, by nlinarith, ?_, by linarith, by linarith⟩
  · rw [hs, inv_mul_le_iff₀ hL2]
    nlinarith
  · rw [hRi]
    nlinarith

/-- The parameter `z_j` (`M8.param`). -/
lemma param_facts {E ℓ ℓin a b : ℝ} {j : ℕ} (hE : E ∈ Set.Icc a b) (hℓ1 : 1 ≤ ℓ) (h28 : 28 ≤ ℓin)
    (hj : j ≤ M8.jFin ℓ ℓin) :
    M8.finTime ℓ < 1 ∧ (M8.param E ℓ j).re ∈ Set.Icc (min a 0) (max b 0) ∧ (M8.param E ℓ j).im = M8.eta ℓ j ∧
      0 < M8.eta ℓ j ∧ (M8.param E ℓ j).im ≤ 1 ∧ |(M8.param E ℓ j).re| ≤ max |a| |b| ∧
      (M8.param E ℓ j).im⁻¹ ≤ ℓ ^ 2 := by
  have hℓ2 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hsF1 : M8.finTime ℓ < 1 := by
    rw [M8.finTime]
    linarith
  have hzre := QD.Lib.M8Shared.param_re_mem hE hsF1.le j
  have hzim : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
  have hη0 : 0 < M8.eta ℓ j := by
    rw [M8.eta]
    positivity
  have h1 : -max |a| |b| ≤ min a 0 := le_min (by linarith [neg_abs_le a, le_max_left |a| |b|])
    (by linarith [abs_nonneg a, le_max_left |a| |b|])
  have h2 : max b 0 ≤ max |a| |b| := max_le (by linarith [le_abs_self b, le_max_right |a| |b|])
    (by linarith [abs_nonneg b, le_max_right |a| |b|])
  have e2 : ℓ ^ (-2 : ℝ) = (ℓ ^ 2)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.rpow_two]
  have h3 : (ℓ ^ 2)⁻¹ ≤ M8.eta ℓ j := by
    rw [M8.eta, ← e2]
    exact le_mul_of_one_le_left hℓ2.le (one_le_pow₀ (by norm_num))
  refine ⟨hsF1, hzre, hzim, hη0, hzim ▸ QD.Lib.M8Shared.eta_le_one hℓ1 h28 hj,
    abs_le.2 ⟨h1.trans hzre.1, hzre.2.trans h2⟩, ?_⟩
  rw [hzim]
  calc (M8.eta ℓ j)⁻¹ ≤ ((ℓ ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) h3
    _ = ℓ ^ 2 := inv_inv _

/-- The consequences of `M8.Orders` used by `row_bound`. -/
lemma orders_facts {Θ ℓ L Cvol : ℝ} {n M : ℕ} (hΘ : 1 ≤ Θ) (hℓ : 1 ≤ ℓ)
    (h : Θ + ℓ ^ 2 + (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ L ^ Cvol) :
    (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ L ^ Cvol ∧ ℓ ≤ L ^ Cvol ∧ (n : ℝ) ^ 3 ≤ L ^ Cvol := by
  have h1 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have h2 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  have h3 : 0 ≤ (M : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A large `M` gives a large `ℓ_in`. -/
lemma ell_large {M : ℕ} {MJ L₁ e ℓin : ℝ} (he : 0 < e) (hM : max (max MJ 1) (max L₁ 1 ^ e⁻¹) ≤ M)
    (hMe : (M : ℝ) ^ e ≤ ℓin) : L₁ ≤ ℓin := by
  have h1 : max L₁ 1 ^ e⁻¹ ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have h2 : (max L₁ 1 ^ e⁻¹) ^ e ≤ (M : ℝ) ^ e := Real.rpow_le_rpow (by positivity) h1 he.le
  rw [Real.rpow_inv_rpow (by positivity) he.ne'] at h2
  exact (le_max_left _ _).trans (h2.trans hMe)

end QD.M8Tail
