module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 14.3: the conditions "`J` large"

Every `J_i` is at least `J₀ = exp(M^{0.9})`, so the paper's "for large `M`" conditions on the length are conditions on `J` that hold
from some point on.
-/

@[expose] public section

open Filter Topology

namespace QD.M9Earlier

/-- The conditions on the length `J` used along one path: `ν₀` the exponent of the crude bounds, `B` the ratio of the logarithms,
`D₀` the confidence, `C` the constant of the flow errors, `K` the Lipschitz constant of `msc`, `ε` the target error and `h₀` the
threshold of Proposition 12.1. -/
structure Large (ν₀ B D₀ C K ε h₀ J : ℝ) : Prop where
  two_le : 2 ≤ J
  threshold : h₀ ≤ J
  small : 2 * J ^ (-(1 / 4 : ℝ)) ≤ J ^ (-(3 * ν₀ / 4))
  upper : 2 * J ^ (3 * ν₀ / 4) ≤ J
  logSide : Real.log 2 + B ^ 3 * Real.log J ≤ J ^ ν₀
  grid : 6 * J ^ (0.6 : ℝ) ≤ J
  prob : B ^ 3 * D₀ * Real.log J ≤ J ^ (0.00003 : ℝ)
  flow : C * J ^ (-0.1 : ℝ) ≤ ε / 2
  trace : J ^ (-(1 / 4 : ℝ)) + J ^ (-7 : ℝ) + K * J ^ (-10 : ℝ) ≤ ε / 2

/-- `a log x ≤ x^b / 2` for large `x`. -/
lemma eventually_mul_log_le (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, a * Real.log x ≤ x ^ b / 2 := by
  have h := (isLittleO_log_rpow_atTop hb).def (c := (2 * (|a| + 1))⁻¹) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hp : 0 ≤ x ^ b := Real.rpow_nonneg (zero_le_one.trans hx1) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  have := mul_le_mul_of_nonneg_right (le_abs_self a) hl
  nlinarith

/-- The conditions hold for all large `J`. -/
lemma eventually_large {ν₀ : ℝ} (hν : 0 < ν₀) (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) (B D₀ C K : ℝ) {ε : ℝ} (hε : 0 < ε) (h₀ : ℝ) :
    ∀ᶠ J : ℝ in atTop, Large ν₀ B D₀ C K ε h₀ J := by
  have hν2 : ν₀ ≤ 1 / 100 := hν1.trans (by
    rw [Real.rpow_neg (by norm_num)]
    norm_num)
  have pow0 : ∀ (A : ℝ) {a : ℝ}, 0 < a → Tendsto (fun J : ℝ => A * J ^ (-a)) atTop (𝓝 0) := fun A a ha => by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul A
  have hsmall : ∀ᶠ J : ℝ in atTop, 2 * J ^ (-(1 / 4 - 3 * ν₀ / 4)) ≤ 1 :=
    (pow0 2 (by linarith)).eventually_le_const one_pos
  have hupper : ∀ᶠ J : ℝ in atTop, 2 * J ^ (-(1 - 3 * ν₀ / 4)) ≤ 1 :=
    (pow0 2 (by linarith)).eventually_le_const one_pos
  have hgrid : ∀ᶠ J : ℝ in atTop, 6 * J ^ (-(0.4 : ℝ)) ≤ 1 :=
    (pow0 6 (by norm_num)).eventually_le_const one_pos
  have hflow : ∀ᶠ J : ℝ in atTop, C * J ^ (-0.1 : ℝ) ≤ ε / 2 :=
    (pow0 C (by norm_num : (0 : ℝ) < 0.1)).eventually_le_const (half_pos hε)
  have htrace : ∀ᶠ J : ℝ in atTop, J ^ (-(1 / 4 : ℝ)) + J ^ (-7 : ℝ) + K * J ^ (-10 : ℝ) ≤ ε / 2 := by
    have h := ((pow0 1 (by norm_num : (0 : ℝ) < 1 / 4)).add (pow0 1 (by norm_num : (0 : ℝ) < 7))).add
      (pow0 K (by norm_num : (0 : ℝ) < 10))
    simp only [one_mul, add_zero] at h
    exact h.eventually_le_const (half_pos hε)
  have hlog2 : ∀ᶠ J : ℝ in atTop, 2 * Real.log 2 ≤ J ^ ν₀ := (tendsto_rpow_atTop hν).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop h₀, hsmall, hupper, hgrid, hflow, htrace, hlog2,
    eventually_mul_log_le (B ^ 3) hν, eventually_mul_log_le (B ^ 3 * D₀) (by norm_num : (0 : ℝ) < 0.00003)]
    with J h2 hh hs hu hg hf ht hl2 hl hp
  have hJ : 0 < J := by linarith
  have split : ∀ a b : ℝ, J ^ a = J ^ (-(b - a)) * J ^ b := fun a b => by
    rw [← Real.rpow_add hJ]
    ring_nf
  refine ⟨h2, hh, ?_, ?_, by linarith, ?_, hp.trans (half_le_self (Real.rpow_nonneg hJ.le _)), hf, ht⟩
  · rw [split (-(1 / 4)) (-(3 * ν₀ / 4)), ← mul_assoc]
    refine mul_le_of_le_one_left (Real.rpow_nonneg hJ.le _) ?_
    rwa [show -(-(3 * ν₀ / 4) - -(1 / 4 : ℝ)) = -(1 / 4 - 3 * ν₀ / 4) by ring]
  · rw [split (3 * ν₀ / 4) 1, ← mul_assoc, Real.rpow_one]
    exact mul_le_of_le_one_left hJ.le hu
  · rw [split 0.6 1, ← mul_assoc, Real.rpow_one]
    refine mul_le_of_le_one_left hJ.le ?_
    rwa [show -(1 - (0.6 : ℝ)) = -0.4 by norm_num]

end QD.M9Earlier
