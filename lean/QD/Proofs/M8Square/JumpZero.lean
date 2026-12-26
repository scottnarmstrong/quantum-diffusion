module

public import QD.Defs.M8.Stopping

/-!
# Lemma 13.10, item (3) of "Left": no jump on falsely initialized samples

Where the `g₀` are not the upper solutions at `s₀`, no side is reached,
so the rule of the corrections (`M8.IsCorrectionRule`) inserts nothing and the comparison path has no jump:
`comparisonPath_eq_left_of_not_upper`. With `comparisonPath_eq_left_of_zero` (no correction inserted at `t`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- No jump of the comparison path at `t` if nothing is inserted there. -/
lemma comparisonPath_eq_left_of_zero {ℓ ℓin : ℝ} {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ}
    (h0 : M8.IsCorrectionTime ℓ ℓin t → Ytilde t = 0) :
    M8.comparisonPath ℓ ℓin Hhat Ytilde t = M8.comparisonPathLeft ℓ ℓin Hhat Ytilde t := by
  unfold M8.comparisonPath M8.comparisonPathLeft
  congr 1
  refine finsum_congr fun s' => ?_
  by_cases hs : s' = t
  · subst hs
    by_cases hct : M8.IsCorrectionTime ℓ ℓin s'
    · rw [h0 hct]
      simp only [finsum_zero]
    · simp only [hct, false_and, finsum_false]
  · have e : (M8.IsCorrectionTime ℓ ℓin s' ∧ s' ≤ t) ↔ (M8.IsCorrectionTime ℓ ℓin s' ∧ s' < t) :=
      and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hs, le_of_lt⟩
    simp only [e]

end QD.M8Square
