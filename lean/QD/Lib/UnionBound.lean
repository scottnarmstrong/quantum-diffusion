module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Library: a union bound over the subsets of a given size
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.UnionBound

/-- A union bound over the sets of `m` coordinates. -/
lemma measure_biUnion_powersetCard_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (J : Finset ι) (m : ℕ)
    (Bad : Finset ι → Set α) {b : ℝ} (hb : ∀ E ∈ J.powersetCard m, μ (Bad E) ≤ ENNReal.ofReal b) :
    μ (⋃ E ∈ J.powersetCard m, Bad E) ≤ ENNReal.ofReal ((J.card : ℝ) ^ m * b) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_pow _ _

end QD.Lib.UnionBound
