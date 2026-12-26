module

public import QD.Lib.L1Shells

/-!
# Library: inclusions and nonemptiness of the `ℓ¹` shells of Definition 19.1

 .
-/

public section

namespace QD.Lib.ShellSets

/-- The shell `𝒮_k` lies in the ball of any radius `l ≥ k`. -/
lemma shellSet_subset_shellBall (x₀ : Site) {k l : ℕ} (hk : k ≤ l) : shellSet x₀ k ⊆ shellBall x₀ l := by
  intro x hx
  rw [QD.Lib.L1Shells.mem_shellSet] at hx
  rw [QD.Lib.L1Shells.mem_shellBall, hx]
  exact_mod_cast hk

/-- Every shell is nonempty. -/
lemma shellSet_nonempty (x₀ : Site) (k : ℕ) : (shellSet x₀ k).Nonempty := by
  refine ⟨x₀ + Pi.single 0 (k : ℤ), QD.Lib.L1Shells.mem_shellSet.2 ?_⟩
  rw [add_sub_cancel_left, Site.norm1, Fin.sum_univ_three]
  simp

end QD.Lib.ShellSets
