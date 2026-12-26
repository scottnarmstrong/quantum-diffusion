module

public import QD.Defs.M2.Directions

/-!
# Library: summing over the chosen sites of the roots (sites and bonds)
-/

public section

namespace QD.Lib.RootSites

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A site is the chosen site of itself and of at most three bonds. -/
lemma sum_root_site_le (F : Λ → ℝ) (hF : ∀ u, 0 ≤ F u) : ∑ bA : Root Λ, F bA.site ≤ 4 * ∑ u, F u := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ b : BondIndex Λ, F b.1.1 ≤ ∑ p : Λ × Fin 3, F p.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Λ × Fin 3 => p.1.1 + coordVec p.2 ∈ Λ)
      (fun p => by simp) (fun p : Λ × Fin 3 => F p.1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hF p.1
  have h2 : ∑ p : Λ × Fin 3, F p.1 = 3 * ∑ u, F u := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  change ∑ u, F u + ∑ b : BondIndex Λ, F b.1.1 ≤ 4 * ∑ u, F u
  linarith

end QD.Lib.RootSites
