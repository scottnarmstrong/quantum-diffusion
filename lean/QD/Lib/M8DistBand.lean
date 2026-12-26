module

public import QD.Defs.M2.Directions
public import QD.Defs.M3.Band

/-!
# Two small facts: monotonicity of band approximations in the accuracy, entries of sums of matrices

* `hasBlockSumBandApprox_of_le`: a band approximation of accuracy `ε` (`QD.M3.HasBlockSumBandApprox`) is one of every accuracy
  `ε' ≥ ε`.
* `norm_sum_apply_le_card_mul`: if each summand's entry `(x, y)` is at most `ε`, the entry of the sum over `𝒮` is at most `|𝒮| ε`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.M8DistBand

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A band approximation at accuracy `ε` is one at every `ε' ≥ ε`. -/
lemma hasBlockSumBandApprox_of_le {b' ε ε' : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : M3.HasBlockSumBandApprox b' ε Z) (hε : ε ≤ ε') : M3.HasBlockSumBandApprox b' ε' Z := by
  obtain ⟨Z', h1, h2, h3⟩ := h
  exact ⟨Z', h1, fun x => (h2 x).trans hε, fun y => (h3 y).trans hε⟩

/-- An entry of a sum over a group of roots is at most `|𝒮| ε` when each summand's entry is at most `ε`. -/
lemma norm_sum_apply_le_card_mul {𝒮 : Finset (Root Λ)} {Z : Root Λ → Matrix Λ Λ ℂ} {ε : ℝ} {x y : Λ}
    (h : ∀ r ∈ 𝒮, ‖Z r x y‖ ≤ ε) : ‖(∑ r ∈ 𝒮, Z r) x y‖ ≤ 𝒮.card * ε := by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

end QD.Lib.M8DistBand
