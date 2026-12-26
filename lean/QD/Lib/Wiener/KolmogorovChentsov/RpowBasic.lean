module

/-
Adapted from DirectedLandscapeDOV (scottnarmstrong/KPZ-directed-landscape, contrib/DirectedLandscapeDOV,
commit 8161c07f773f84cf28ac802f5cd94ade7542357f), file
`PathLaws/KolmogorovChentsov/RpowBasic.lean`;
contributed by Chris Janjigian. Licensed under the Apache License, Version 2.0 (see that repository's LICENSE).
Changes: module and namespace renamed into `QD.Lib.Wiener`.
-/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Elementary powers in `ℝ≥0∞` for Kolmogorov–Chentsov chaining

Finite supremum and sum bounds, and real-to-extended-real conversions for `thm:KC`.
-/

@[expose] public section

namespace QD.Lib.Wiener

open MeasureTheory
open scoped ENNReal

/-- A finite supremum raised to a positive power is at most the sum of the powers (`thm:KC`). -/
theorem iSup_finset_rpow_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {ν : ℝ}
    (hν : 0 < ν) : (⨆ i ∈ s, g i) ^ ν ≤ ∑ i ∈ s, g i ^ ν := by
  have h := (ENNReal.orderIsoRpow ν hν).map_iSup₂ (fun i (_ : i ∈ s) => g i)
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [h]
  exact iSup₂_le fun i hi => Finset.single_le_sum (f := fun j => g j ^ ν) (fun j _ => zero_le) hi

/-- Subadditivity of `x ↦ x ^ ν` for `0 < ν ≤ 1` in the small-moment case of `thm:KC`. -/
theorem rpow_finsetSum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {ν : ℝ}
    (h0 : 0 < ν) (h1 : ν ≤ 1) : (∑ i ∈ s, a i) ^ ν ≤ ∑ i ∈ s, a i ^ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos h0]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add (le_refl _) ih)

/-- Convert the distance moment in `thm:KC` to an extended-distance power. -/
theorem ofReal_dist_rpow {S : Type*} [PseudoMetricSpace S] (x y : S) {ν : ℝ} (hν : 0 ≤ ν) :
    ENNReal.ofReal (dist x y ^ ν) = edist x y ^ ν := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hν]

/-- Convert the powered metric ratio used in `thm:KC` to extended-real powers. -/
theorem ofReal_rpow_div_rpow {a b ν p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hν : 0 ≤ ν) :
    ENNReal.ofReal (a ^ ν / b ^ p) = ENNReal.ofReal a ^ ν / ENNReal.ofReal b ^ p := by
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hb p),
    ← ENNReal.ofReal_rpow_of_nonneg ha hν, ← ENNReal.ofReal_rpow_of_pos hb]

end QD.Lib.Wiener

end
