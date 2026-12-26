module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QD.Defs.M1.Shifted

/-!
# Library: the null sequences of the choice of `M₀` (`exists_small`) and the lower bound `h ≥ 1/√2`
-/

@[expose] public section

open Filter Topology

namespace QD.Lib.BlockRun

/-- Eventual smallness of a multiple of a null sequence. -/
lemma exists_small {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → k * g M < ε := by
  have h := hg.const_mul k
  rw [mul_zero] at h
  exact eventually_atTop.1 (h.eventually_lt_const hε)

lemma tendsto_rpow_neg_nat {p : ℝ} (hp : 0 < p) : Tendsto (fun M : ℕ => (M : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

lemma tendsto_inv_sq_nat : Tendsto (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

lemma tendsto_log_div_nat : Tendsto (fun M : ℕ => (1 + Real.log M) / M) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x⁻¹ + Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 (0 + 0)) :=
    tendsto_inv_atTop_zero.add (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  rw [add_zero] at h1
  refine (h1.comp tendsto_natCast_atTop_atTop).congr fun M => ?_
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  rw [add_div, one_div]

/-- `h(t) ≥ 1/√2` for `0 ≤ t` and `η ≤ 1`. -/
lemma inv_sqrt_two_le {t η : ℝ} (ht : 0 ≤ t) (hη : η ≤ 1) (hb : 0 < 1 - t + η) :
    1 / √2 ≤ heightLength (1 - t) η := by
  unfold heightLength
  rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ (Real.sqrt_pos.2 hb) (Real.sqrt_le_sqrt (by linarith))

end QD.Lib.BlockRun
