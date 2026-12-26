module

public import QD.Defs.M2.ItoIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lemma 18.6: time integrals of a drift cut to the last interval `[s_b, 1]`

The drift of Itô's formula is cut to `[s_b, 1]` so that it is integrable from `s_b` to every time; it agrees with the drift
on `[s_b, 1]`; the pair `(0, D)` integrates componentwise.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.RowsTestCore

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The drift cut to `[s_b, 1]`. -/
noncomputable def cut (sb : ℝ≥0) (f : ℝ≥0 → V) (s : ℝ≥0) : V := if sb ≤ s ∧ s ≤ 1 then f s else 0

omit [NormedSpace ℝ V] in
/-- A drift integrable on `[s_b, 1]`, cut to `[s_b, 1]`, is integrable from `s_b` to every time. -/
lemma intervalIntegrable_cut {sb : ℝ≥0} {f : ℝ≥0 → V}
    (hf : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume sb 1) (hsb : sb ≤ 1) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => cut sb f s.toNNReal) volume sb t := by
  have hsb' : (sb : ℝ) ≤ 1 := by exact_mod_cast hsb
  have hon : IntegrableOn (fun s : ℝ => f s.toNNReal) (Set.Ioc (sb : ℝ) 1) := hf.1
  have hi : Integrable ((Set.Ioc (sb : ℝ) 1).indicator fun s => f s.toNNReal) :=
    (integrable_indicator_iff measurableSet_Ioc).2 hon
  refine intervalIntegrable_iff.2 (hi.integrableOn.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).2 ?_))
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ (sb : ℝ) := compl_mem_ae_iff.2 (measure_singleton _)
  filter_upwards [hne] with s hs hmem
  have h0 : 0 ≤ s := by
    rcases (Set.mem_uIoc.1 hmem) with h | h
    · exact sb.coe_nonneg.trans h.1.le
    · exact t.coe_nonneg.trans h.1.le
  have hiff : s ∈ Set.Ioc (sb : ℝ) 1 ↔ sb ≤ s.toNNReal ∧ s.toNNReal ≤ 1 := by
    rw [Set.mem_Ioc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal s h0, NNReal.coe_one,
      (Ne.symm hs).le_iff_lt]
  unfold cut
  by_cases h : s ∈ Set.Ioc (sb : ℝ) 1
  · rw [Set.indicator_of_mem h, ite_eq_left_iff.2 fun h' => absurd (hiff.1 h) h']
  · rw [Set.indicator_of_notMem h, ite_eq_right_iff.2 fun h' => absurd (hiff.2 h') h]

/-- The cut drift has the same integral from `s_b` to `t ∈ [s_b, 1]`. -/
lemma timeIntegral_cut {sb t : ℝ≥0} (f : ℝ≥0 → V) (hst : sb ≤ t) (ht : t ≤ 1) :
    timeIntegral (cut sb f) sb t = timeIntegral f sb t := by
  unfold timeIntegral
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hst' : (sb : ℝ) ≤ t := by exact_mod_cast hst
  rw [Set.uIcc_of_le hst'] at hs
  have h0 : 0 ≤ s := sb.coe_nonneg.trans hs.1
  have h1 : sb ≤ s.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s h0]
    exact hs.1
  have h2 : s.toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s h0, NNReal.coe_one]
    exact hs.2.trans (by exact_mod_cast ht)
  simp only [cut, h1, h2, and_self, ite_true]

/-- The time integral of the pair `(0, D)` is `(0, ∫ D)`. -/
lemma timeIntegral_zero_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace V]
    [CompleteSpace W] {f : ℝ≥0 → V} {a b : ℝ≥0}
    (hf : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume a b) :
    timeIntegral (fun s => ((0 : W), f s)) a b = ((0 : W), timeIntegral f a b) := by
  unfold timeIntegral
  exact (ContinuousLinearMap.inr ℝ W V).intervalIntegral_comp_comm hf

end QD.Lib.RowsTestCore
