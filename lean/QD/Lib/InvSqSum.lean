module

public import Mathlib.Analysis.PSeries

/-!
# Library: `∑_{j < N} (1 + j)^{-2} ≤ 2`
-/

public section

namespace QD.Lib.InvSqSum

/-- `∑_{j ≥ 0} (1 + j)^{-2} ≤ 2`, over any range. -/
lemma sum_range_inv_sq_le (N : ℕ) : ∑ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e : ∑ j ∈ Finset.range N, ((1 + (j : ℝ)) ^ 2)⁻¹ = ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_nbij' (fun j => j + 1) (fun i => i - 1) (fun j hj => ?_) (fun i hi => ?_) (fun j _ => by simp)
      (fun i hi => ?_) (fun j _ => ?_)
    · simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ioo]
      omega
    · simp only [Finset.mem_Ioo] at hi
      simp only [Finset.mem_range]
      omega
    · simp only [Finset.mem_Ioo] at hi
      omega
    · push_cast
      ring_nf
  rw [e]
  refine h.trans ?_
  norm_num

end QD.Lib.InvSqSum
