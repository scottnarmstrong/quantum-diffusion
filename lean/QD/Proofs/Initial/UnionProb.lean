module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Proposition 10.3: the union of the exceptional events

A null event, six events of probability at most `t/8` each, and two families indexed by the pairs of sites whose total
probabilities are at most `t/8` each: the union has probability at most `t`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Initial

/-- **The union bound.** -/
lemma prob_union_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι] {Bad N0 : Set Ω}
    {B1 B2 B3 B4 B5 B6 : Set Ω} {Bm Bp : ι → ι → Set Ω} {t u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hN0 : P N0 = 0)
    (h1 : P B1 ≤ ENNReal.ofReal (t / 8)) (h2 : P B2 ≤ ENNReal.ofReal (t / 8)) (h3 : P B3 ≤ ENNReal.ofReal (t / 8))
    (h4 : P B4 ≤ ENNReal.ofReal (t / 8)) (h5 : P B5 ≤ ENNReal.ofReal (t / 8)) (h6 : P B6 ≤ ENNReal.ofReal (t / 8))
    (hBm : ∀ x y, P (Bm x y) ≤ ENNReal.ofReal u) (hBp : ∀ x y, P (Bp x y) ≤ ENNReal.ofReal v)
    (hu : (Fintype.card ι : ℝ) ^ 2 * u ≤ t / 8) (hv : (Fintype.card ι : ℝ) ^ 2 * v ≤ t / 8)
    (hsub : Bad ⊆ N0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ ⋃ x, ⋃ y, (Bm x y ∪ Bp x y)) : P Bad ≤ ENNReal.ofReal t := by
  have ht8 : 0 ≤ t / 8 := le_trans (by positivity) hu
  have hU : P (⋃ x, ⋃ y, (Bm x y ∪ Bp x y)) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (u + v)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ x, P (⋃ y, (Bm x y ∪ Bp x y)) ≤ ∑ _x : ι, ∑ _y : ι, ENNReal.ofReal (u + v) := by
          refine Finset.sum_le_sum fun x _ => (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [ENNReal.ofReal_add hu0 hv0]
          exact (measure_union_le _ _).trans (add_le_add (hBm x y) (hBp x y))
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (u + v)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]
  have hle : ∀ A B : Set Ω, P (A ∪ B) ≤ P A + P B := fun A B => measure_union_le A B
  calc P Bad ≤ P (N0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ ⋃ x, ⋃ y, (Bm x y ∪ Bp x y)) := measure_mono hsub
    _ ≤ P N0 + P B1 + P B2 + P B3 + P B4 + P B5 + P B6 + P (⋃ x, ⋃ y, (Bm x y ∪ Bp x y)) := by
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        refine (hle _ _).trans (add_le_add ?_ le_rfl)
        exact hle _ _
    _ ≤ 0 + ENNReal.ofReal (t / 8) + ENNReal.ofReal (t / 8) + ENNReal.ofReal (t / 8) + ENNReal.ofReal (t / 8) +
        ENNReal.ofReal (t / 8) + ENNReal.ofReal (t / 8) + ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * (u + v)) := by
        rw [hN0]; gcongr
    _ = ENNReal.ofReal (6 * (t / 8) + (Fintype.card ι : ℝ) ^ 2 * (u + v)) := by
        rw [zero_add, ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [← ENNReal.ofReal_add ht8 ht8, ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ t / 8 + t / 8) ht8,
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ t / 8 + t / 8 + t / 8) ht8,
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ t / 8 + t / 8 + t / 8 + t / 8) ht8,
          ← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ t / 8 + t / 8 + t / 8 + t / 8 + t / 8) ht8]
        ring_nf
    _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (by nlinarith)

end QD.Initial
