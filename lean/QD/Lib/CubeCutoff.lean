module

public import QD.Defs.M3.Band
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Library: a cube cutoff with values in `[0, 1]`

A smooth bump on `Fin 3 → ℝ` (sup norm) equal to one on the unit ball and zero outside the ball of radius two is a cube cutoff
(`M3.IsCubeCutoff`) with values in `[0, 1]` (`exists_cubeCutoff`).
-/

@[expose] public section

namespace QD.Lib.CubeCutoff

/-- A cube cutoff with values in `[0, 1]`. -/
lemma exists_cubeCutoff : ∃ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ ∧ ∀ v, 0 ≤ χ v ∧ χ v ≤ 1 := by
  let f : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨f, ⟨f.contDiff, fun v hv => f.one_of_mem_closedBall ?_, fun v hv => f.zero_of_le_dist ?_⟩,
    fun v => ⟨f.nonneg, f.le_one⟩⟩
  · rwa [Metric.mem_closedBall, dist_zero_right]
  · rw [dist_zero_right]
    exact hv.le

end QD.Lib.CubeCutoff
