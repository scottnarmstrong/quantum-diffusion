module

public import QD.Defs.M14.Shells

/-!
# Library: the number of sites of an `ℓ¹` ball, and a triangle inequality for the operator norm

`|𝖢| ≤ (2l + 1)³` for the ball `𝖢 = {x : |x - x₀|₁ ≤ l}` of Definition 19.1, and
`‖T'‖ ≤ ‖T' - T‖ + ‖T‖` for `matOpNorm`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.BallCount

/-- The number of sites of a ball of radius `l`. -/
lemma card_ball_le_cube (x₀ : Site) (l : ℕ) : ((shellBall x₀ l).card : ℝ) ≤ (2 * (l : ℝ) + 1) ^ 3 := by
  have h : (shellBall x₀ l).card ≤ (2 * l + 1) ^ 3 := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Pi.card_Icc]
    have h1 : ∀ i : Fin 3, (Finset.Icc (x₀ i - (l : ℤ)) (x₀ i + (l : ℤ))).card = 2 * l + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    exact (Finset.prod_congr rfl fun i _ => h1 i).trans (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  exact_mod_cast h

/-- `‖T'‖ ≤ ‖T' - T‖ + ‖T‖`. -/
lemma matOpNorm_le_sub_add {n : Type*} [Fintype n] [DecidableEq n] (T' T : Matrix n n ℂ) :
    matOpNorm T' ≤ matOpNorm (T' - T) + matOpNorm T := by
  unfold matOpNorm
  conv_lhs => rw [← sub_add_cancel T' T]
  rw [map_add]
  exact norm_add_le _ _

end QD.Lib.BallCount
