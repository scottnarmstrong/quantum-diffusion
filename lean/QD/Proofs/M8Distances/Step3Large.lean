module

public import QD.Lib.M8Shared
public import QD.Lib.HeightLength
public import QD.Defs.M3.Columns

/-!
# Lemma 13.8, Step 3 (Step 3): the "large `ℓ_in`" facts

The scale facts that Step 3 (proof of Lemma 13.8) uses for `ℓ_in` large, in the form in which Proposition 7.1 and
`QD.M8Distances.paramClauses_of_stop` take them. `QD.Lib.M8Shared.large_length` gives, eventually in `L`, `R = L^{10^{-16}} ≥ 2`,
`C_vol log L ≤ R` and `L^{-0.01} ≤ R^{-2}/10`; from these and `M8.Orders`:
* `lengthR_eq_radius`: `R` of Proposition 7.1 at `ν₀ = 10^{-16}` is `M8.radius`;
* `two_rpow_le_radius_inv`: `2ℓ_in^{-0.01} ≤ R⁻¹`;
* `log_le_radius`: `log(n + M) ≤ R` (from `n³ + M² ≤ ℓ_in^{C_vol}`);
* `half_le_heightLength`: `ℓ_in/2 ≤ h_j(t)` on `[s₀, 1]` for `j ≤ j_fin` (`1 - t + η_j ≤ 3ℓ_in^{-2}`, `QD.Lib.M8Shared.eta_le`).
-/

@[expose] public section

namespace QD.M8Distances

/-- `log(n + M) ≤ R` from the volume order `n³ + M² ≤ ℓ_in^{C_vol}` and `C_vol log ℓ_in ≤ R`. -/
lemma log_le_radius {M : ℕ} {Θ ℓ L Cvol : ℝ} {n qpol qStar qin : ℕ} (hO : M8.Orders M Θ ℓ L n Cvol qpol qStar qin)
    (hΘ : 0 ≤ Θ) (hn : 1 ≤ n) (hM : 1 ≤ M) (hL : 0 < L) (hlog : Cvol * Real.log L ≤ M8.radius L) :
    Real.log ((n : ℝ) + M) ≤ M8.radius L := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn' (by norm_num)
  have h2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ hM' (by norm_num)
  have hsum : (n : ℝ) + M ≤ L ^ Cvol := by nlinarith [hO.1, sq_nonneg ℓ]
  calc Real.log ((n : ℝ) + M) ≤ Real.log (L ^ Cvol) := Real.log_le_log (by linarith) hsum
    _ = Cvol * Real.log L := Real.log_rpow hL _
    _ ≤ M8.radius L := hlog

/-- `ℓ_in/2 ≤ h_j(t) = (1 - t + η_j)^{-1/2}` for `t ∈ [s₀, 1]` and `j ≤ j_fin`. -/
lemma half_le_heightLength {ℓ L t : ℝ} (hL : 1 ≤ L) (hLℓ : L ≤ ℓ) {j : ℕ} (hj : j ≤ M8.jFin ℓ L)
    (ht0 : M8.startTime L ≤ t) (ht1 : t ≤ 1) : L / 2 ≤ heightLength (1 - t) (M8.eta ℓ j) := by
  have hL0 : 0 < L := by linarith
  have hη : M8.eta ℓ j ≤ 2 * L ^ (-2 : ℝ) := QD.Lib.M8Shared.eta_le hL hLℓ hj
  have hℓ0 : 0 < ℓ := by linarith
  have hη0 : 0 < M8.eta ℓ j := by unfold M8.eta; positivity
  have hLm : L ^ (-2 : ℝ) = (L ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
  have hτ : 1 - t ≤ L ^ (-2 : ℝ) := by unfold M8.startTime at ht0; linarith
  have hx : 0 < 1 - t + M8.eta ℓ j := by linarith
  have hx3 : 1 - t + M8.eta ℓ j ≤ 3 * (L ^ 2)⁻¹ := by rw [← hLm]; linarith
  have hsq : (L / 2) ^ 2 ≤ heightLength (1 - t) (M8.eta ℓ j) ^ 2 := by
    rw [QD.Lib.HeightLength.heightLength_sq hx]
    have h1 : (3 * (L ^ 2)⁻¹)⁻¹ ≤ (1 - t + M8.eta ℓ j)⁻¹ := inv_anti₀ hx hx3
    have h2 : (3 * (L ^ 2)⁻¹)⁻¹ = L ^ 2 / 3 := by field_simp
    nlinarith [sq_nonneg L]
  exact (pow_le_pow_iff_left₀ (by linarith) (Real.rpow_nonneg hx.le _) two_ne_zero).1 hsq

/-- The side `n = ⌈ℓ^{100}⌉` is at least one. -/
lemma one_le_sideLength {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : 1 ≤ M8.sideLength ℓ :=
  Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne'

end QD.M8Distances
