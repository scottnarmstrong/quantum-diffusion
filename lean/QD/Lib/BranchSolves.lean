module

public import QD.Defs.M1.Shifted

/-!
# Library: the branch of §10 solves the shifted equation

The trace field on the branch of the statements of §10 (the upper solution at `z = E + iη`, `η > 0`, or the positive branch at
`z = E`, `η = 0`) solves the shifted equation at `z = E + iη`. (Moved from the proof of `M6ToStopClaim`.)
-/

public section

namespace QD.Lib.BranchSolves

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma solves_of_branch {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ}
    {s E η : ℝ} (hη : 0 ≤ η) {g : Λ → ℂ}
    (h : if 0 < η then IsUpperSolution H' S s ⟨E, η⟩ g else IsPositiveBranch H' S s E g) :
    SolvesShifted H' S s ⟨E, η⟩ g := by
  split_ifs at h with h0
  · exact h.2.1
  · have e : (⟨E, η⟩ : ℂ) = (E : ℂ) := by
      rw [le_antisymm (not_lt.1 h0) hη]
      rfl
    rw [e]
    exact h.2.1

end QD.Lib.BranchSolves
