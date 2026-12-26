module

public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Walk
public import QD.Defs.Setting.Inputs

/-!
# Library: orbital projections, scalar site-diagonal matrices and the length of the profile

Moved for Proposition 13.2: the orbital projection `P_Q` is idempotent (also used in the Schatten bounds), a constant
site-diagonal matrix is a scalar (also in Lemma 13.9), and the profile `p_J` increases with its length
`J` (also in the proof of Proposition 12.4).
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.OrbProfileTools

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orbital projection is idempotent. -/
lemma orbProjSet_mul_self (Q : Finset (Fin 3 → ℤ)) :
    (orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * orbProjSet M Q = orbProjSet M Q := by
  unfold orbProjSet
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

/-- A constant site-diagonal matrix is a scalar. -/
lemma orbDiag_const {σ : Type*} [DecidableEq σ] (c : ℂ) :
    (orbDiag (fun _ => c) : Matrix (σ × Fin M) (σ × Fin M) ℂ) = c • 1 := by
  ext p q
  rcases eq_or_ne p q with rfl | h
  · simp [orbDiag]
  · simp [orbDiag, h]

/-- The profile increases with its length. -/
lemma profile_mono_length {Cpr q J J' : ℝ} (hC : 0 < Cpr) (hq : 0 < q) (hJ : 0 < J) (hJJ : J ≤ J')
    (x y : Fin 3 → ℤ) : profile Cpr q J x y ≤ profile Cpr q J' x y := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  have hJ' : 0 < J' := hJ.trans_le hJJ
  unfold profile
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
  refine Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg one_pos (div_nonneg hd (by positivity))) ?_
    (by linarith)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hd (by positivity)
    (mul_le_mul_of_nonneg_left hJJ (by positivity)))

end QD.Lib.OrbProfileTools
