module

public import QD.Lib.BlockRunTimes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Library: the integral of `h²` over the far interval (proof of Lemma 10.9)

"By (10.7) the bracket density of the ratio is bounded by a fixed multiple of `h²/M`, hence the integrated bracket by a fixed
multiple of `(1 + log M)/M`": with `h(u)² = (1 - u + η)⁻¹`, `∫₀ˢ h² = log((1 + η)/(1 - s + η)) ≤ log 2 + 2 log L` if `h(s) ≤ L`
and `η ≤ 1`.
-/

public section

namespace QD.Lib.BlockRun

open Real

lemma heightLength_sq {u η : ℝ} (hb : 0 < 1 - u + η) : heightLength (1 - u) η ^ 2 = (1 - u + η)⁻¹ := by
  rw [heightLength_eq _ _ hb, inv_pow, Real.sq_sqrt hb.le]

/-- `∫₀ˢ (1 - u + η)⁻¹ du = log((1 + η)/(1 - s + η))`. -/
lemma integral_inv_base {η s : ℝ} (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) :
    ∫ u in (0 : ℝ)..s, (1 - u + η)⁻¹ = Real.log ((1 + η) / (1 - s + η)) := by
  have e : (fun u : ℝ => (1 - u + η)⁻¹) = fun u => (fun x : ℝ => x⁻¹) ((1 + η) - u) := by
    funext u
    ring_nf
  rw [e, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) (1 + η)]
  have h1 : 0 < 1 + η - s := by linarith
  have h2 : 0 < 1 + η - 0 := by linarith
  rw [integral_inv_of_pos h1 h2]
  congr 1
  ring_nf

/-- `∫₀ˢ h² ≤ log 2 + 2 log L` if `h(s) ≤ L` and `η ≤ 1`. -/
lemma integral_inv_base_le {η s L : ℝ} (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (hη : η ≤ 1) (hL : 0 < L)
    (hsL : heightLength (1 - s) η ≤ L) :
    ∫ u in (0 : ℝ)..s, (1 - u + η)⁻¹ ≤ Real.log 2 + 2 * Real.log L := by
  rw [integral_inv_base hs0 hs]
  have h1 : (L ^ 2)⁻¹ ≤ 1 - s + η := (heightLength_le_iff hs hL).1 hsL
  have h1η : 0 < 1 + η := by linarith
  have h2 : (1 + η) / (1 - s + η) ≤ 2 * L ^ 2 := by
    rw [div_le_iff₀ hs]
    have h3 : 1 ≤ L ^ 2 * (1 - s + η) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
      rwa [mul_inv_cancel₀ (pow_ne_zero 2 hL.ne')] at this
    nlinarith
  calc Real.log ((1 + η) / (1 - s + η)) ≤ Real.log (2 * L ^ 2) := Real.log_le_log (div_pos h1η hs) h2
    _ = Real.log 2 + 2 * Real.log L := by
      rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hL.ne'), Real.log_pow]
      push_cast
      ring

/-- `log 2 + 2 log L ≤ (1 + 2b)(1 + log M)` for `L ≤ M^b`, `1 ≤ M`. -/
lemma log_bound_le {L b M : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hM : 1 ≤ M) (hLM : L ≤ M ^ b) :
    Real.log 2 + 2 * Real.log L ≤ (1 + 2 * b) * (1 + Real.log M) := by
  have hM0 : 0 < M := by linarith
  have h1 : Real.log L ≤ b * Real.log M := by
    calc Real.log L ≤ Real.log (M ^ b) := Real.log_le_log hL hLM
      _ = b * Real.log M := Real.log_rpow hM0 b
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h3 : 0 ≤ Real.log M := Real.log_nonneg hM
  nlinarith

end QD.Lib.BlockRun
