module

public import QD.Proofs.Blocks.Core4

/-!
# Proposition 21.1, glue: entries from forms

The entries of the boundary blocks `[Im G]_{xy}` are bounded on `[a, b]` by the form bound of `energy_bound` at basis
vectors; this is the bound `hbd` of `integrable_target`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix

namespace QD.Blocks

variable {M : ℕ}

/-- A uniform bound of the forms at unit vectors bounds every entry. -/
lemma entry_le_of_form {B : Matrix (Fin M) (Fin M) ℂ} {C : ℝ}
    (h : ∀ u v : EuclideanSpace ℂ (Fin M), ‖u‖ = 1 → ‖v‖ = 1 → ‖star u.ofLp ⬝ᵥ (B *ᵥ v.ofLp)‖ ≤ C) (o o' : Fin M) :
    ‖B o o'‖ ≤ C := by
  have hu : ‖EuclideanSpace.single o (1 : ℂ)‖ = 1 := by simp
  have hv : ‖EuclideanSpace.single o' (1 : ℂ)‖ = 1 := by simp
  have e : star (EuclideanSpace.single o (1 : ℂ)).ofLp ⬝ᵥ (B *ᵥ (EuclideanSpace.single o' (1 : ℂ)).ofLp) = B o o' := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [← e]
  exact h _ _ hu hv

end QD.Blocks
