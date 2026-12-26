module

public import QD.Lib.BallCount

/-!
# Proposition 22.3: the number of orbitals of a shell ball

proof of Proposition 22.2: the constants of Step 4 depend on the number of orbitals of `𝖢⁺ = 𝖢_{l+1}(x₀)`, at most
`(2l + 3)³ M`, uniformly in `x₀` (`QD.Lib.BallCount.card_ball_le_cube`).
-/

@[expose] public section

namespace QD.Wide

lemma card_orbitals_le {M : ℕ} (x₀ : Site) (l : ℕ) :
    (Fintype.card (shellBall x₀ (l + 1) × Fin M) : ℝ) ≤ (2 * l + 3) ^ 3 * M := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have h := QD.Lib.BallCount.card_ball_le_cube x₀ (l + 1)
  push_cast at h ⊢
  have e : (2 * ((l : ℝ) + 1) + 1) = 2 * l + 3 := by ring
  rw [e] at h
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end QD.Wide
