module

public import QD.Proofs.DelmotteHeatKernel.Energy
public import QD.Lib.Nash

/-!
# The energy dominates the squared gradient

The Nash inequality on `ℤ³` and Nash's decay recursion are the library module `QD.Lib.Nash`; here only
`energy_ge`: `c_* G(f) ≤ E(f)` for conductances `≥ c_*`.
-/

@[expose] public section

open Function QD.Lib.WalkOps QD.Lib.Nash

namespace QD.DelmotteHeatKernel

/-- The energy dominates `c_* G(f)`. -/
lemma energy_ge {c : Cond} {cstar : ℝ} (hc : ∀ x j, cstar ≤ c x j) {f : Site → ℝ} (hf : f.HasFiniteSupport) :
    cstar * grad f ≤ energy c f := by
  unfold grad energy
  rw [mul_finsum]
  refine finsum_le_finsum ?_ ?_ fun x => ?_
  · exact fs_cmul (fs_sum Finset.univ fun j => fs_sq (fs_sub (fs_shift hf _) hf)) _
  · exact fs_sum Finset.univ fun j => (fs_sq (fs_sub (fs_shift hf _) hf)).mul_right _
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc x j) (sq_nonneg _)

end QD.DelmotteHeatKernel
