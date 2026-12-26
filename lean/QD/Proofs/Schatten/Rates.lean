module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The damping rate of `Ξ = γ_{|k|}² 𝖿² h⁴` (proof of Lemma 8.18)

`(log Ξ)' ≥ 2 (log γ_{|k|})' ≥ (3/4)|k| h̃²`, in integrated form, when `𝖿` and `h` increase.
-/

@[expose] public section

open MeasureTheory

namespace QD.Schatten

lemma log_Xi_eq {γ f h : ℝ} (hγ : 0 < γ) (hf : 0 < f) (hh : 0 < h) :
    Real.log (γ ^ 2 * f ^ 2 * h ^ 4) = 2 * Real.log γ + 2 * Real.log f + 4 * Real.log h := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **The integrated damping rate.** -/
lemma rate_Xi {γt ff hf htf : ℝ → ℝ} {j : ℕ} {t₁ t₂ : ℝ}
    (hγ₁ : 0 < γt t₁) (hγ₂ : 0 < γt t₂) (hf₁ : 0 < ff t₁) (hf₂ : 0 < ff t₂) (hh₁ : 0 < hf t₁) (hh₂ : 0 < hf t₂)
    (hint : IntervalIntegrable (fun t => 3 / 8 * (j : ℝ) * htf t ^ 2) volume t₁ t₂)
    (hrate : ∫ t in t₁..t₂, 3 / 8 * (j : ℝ) * htf t ^ 2 ≤ Real.log (γt t₂) - Real.log (γt t₁))
    (hfm : Real.log (ff t₁) ≤ Real.log (ff t₂)) (hhm : Real.log (hf t₁) ≤ Real.log (hf t₂)) :
    IntervalIntegrable (fun t => 3 / 4 * (j : ℝ) * htf t ^ 2) volume t₁ t₂ ∧
      ∫ t in t₁..t₂, 3 / 4 * (j : ℝ) * htf t ^ 2 ≤
        Real.log (γt t₂ ^ 2 * ff t₂ ^ 2 * hf t₂ ^ 4) - Real.log (γt t₁ ^ 2 * ff t₁ ^ 2 * hf t₁ ^ 4) := by
  have e : (fun t => 3 / 4 * (j : ℝ) * htf t ^ 2) = fun t => 2 * (3 / 8 * (j : ℝ) * htf t ^ 2) := by
    funext t
    ring
  refine ⟨by rw [e]; exact hint.const_mul 2, ?_⟩
  rw [e, intervalIntegral.integral_const_mul, log_Xi_eq hγ₂ hf₂ hh₂, log_Xi_eq hγ₁ hf₁ hh₁]
  linarith

end QD.Schatten
