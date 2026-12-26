module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Borel–Cantelli for the exceptional probabilities `C r^{-3}`

proof of Theorem 1 ("The exceptional probabilities in Proposition 3.7 for `F = F_0` are summable over
the integers `r`. By the Borel–Cantelli lemma, there is an event of probability one on which the estimate of that proposition
holds for all large integers `r`"), and the same for Proposition 3.8 (proof of Theorem 3). Mathlib's `ae_eventually_notMem` works
with the outer measure, so the exceptional sets need not be measurable.
-/

@[expose] public section

open MeasureTheory Filter

namespace QD.Lib.RandomTwo

/-- **Borel–Cantelli** for exceptional probabilities `≤ K r^{-3}` from some `r₀` on. -/
theorem ae_eventually_notMem_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : ℕ → Set Ω} {K : ℝ} {r₀ : ℕ} (h : ∀ r : ℕ, r₀ ≤ r → P (s r) ≤ ENNReal.ofReal (K * (r : ℝ) ^ (-3 : ℝ))) :
    ∀ᵐ w ∂P, ∀ᶠ r in atTop, w ∉ s r := by
  classical
  set s' : ℕ → Set Ω := fun r => if r₀ ≤ r then s r else ∅
  have hs' : ∀ r, P (s' r) ≤ ENNReal.ofReal (|K| * (r : ℝ) ^ (-3 : ℝ)) := by
    intro r
    by_cases hr : r₀ ≤ r
    · simp only [s', ite_eq_left hr]
      exact (h r hr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (Nat.cast_nonneg r) _)))
    · simp [s', hr]
  have hsum : Summable fun r : ℕ => |K| * (r : ℝ) ^ (-3 : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left _
  have hfin : ∑' r, P (s' r) ≠ ⊤ := ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hs')
  filter_upwards [ae_eventually_notMem hfin] with w hw
  filter_upwards [hw, eventually_ge_atTop r₀] with r h1 h2
  simpa [s', h2] using h1

end QD.Lib.RandomTwo
