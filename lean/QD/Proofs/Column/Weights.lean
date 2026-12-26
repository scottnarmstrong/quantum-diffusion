module

public import QD.Lib.Resolvent
public import QD.Lib.SiteTrace
public import QD.Defs.M4.Bounds

/-!
# Lemma 8.19: weights and block norms

Source: §8.5 and the proof of Lemma 8.19.
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized squared block norm of either orientation is bounded by `Re (𝒳_{xy} + 𝒳_{yx})`. -/
lemma blockSq_le_re_add (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (h : G' = G ∨ G' = Gᴴ) (x y : Λ) :
    blockSq G' x y ≤ (twoRes G Gᴴ x y + twoRes G Gᴴ y x).re := by
  have h11 : ∀ a b : Λ, 0 ≤ (twoRes G Gᴴ a b).re := fun a b => by
    rw [twoRes_conjTranspose, Complex.ofReal_re]
    exact blockSq_nonneg G a b
  have h12 : blockSq G' x y = (twoRes G' G'ᴴ x y).re := by
    rw [twoRes_conjTranspose, Complex.ofReal_re]
    rfl
  rw [h12, Complex.add_re]
  rcases h with e | e
  · rw [e]
    exact le_add_of_nonneg_right (h11 _ _)
  · rw [e, Matrix.conjTranspose_conjTranspose, twoRes_swap G Gᴴ, Matrix.transpose_apply]
    exact le_add_of_nonneg_left (h11 _ _)

/-- `w_j ≤ 24 (1 + C_w) h̃²`. -/
lemma weightBound_le {Cw Cw' h ht : ℝ} (h0 : 0 ≤ Cw') (h1 : Cw' ≤ Cw) (hh0 : 0 < h) (hht : h ≤ ht) (q : ℕ)
    (j : Fin 3 → ℕ) :
    0 ≤ M4.weightBound Cw' ht h q j ∧ M4.weightBound Cw' ht h q j ≤ 24 * (1 + Cw) * ht ^ 2 := by
  have hht0 : 0 < ht := hh0.trans_le hht
  have hθ : 0 ≤ M4.thetaIndex q j :=
    le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one
  have h8 : (ht ^ 2) ^ (1 - M4.thetaIndex q j) * (h ^ 2) ^ M4.thetaIndex q j ≤ ht ^ 2 := by
    have h9 : (h ^ 2) ^ M4.thetaIndex q j ≤ (ht ^ 2) ^ M4.thetaIndex q j :=
      Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ hh0.le hht 2) hθ
    refine (mul_le_mul_of_nonneg_left h9 (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq ?_
    rw [← Real.rpow_add (pow_pos hht0 2), sub_add_cancel, Real.rpow_one]
  have h10 : 0 ≤ (ht ^ 2) ^ (1 - M4.thetaIndex q j) * (h ^ 2) ^ M4.thetaIndex q j :=
    mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg _) _)
  have h11 : 0 ≤ 1 + Cw' := by linarith
  exact ⟨mul_nonneg (mul_nonneg (by norm_num) h11) h10,
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) h8 h10
      (mul_nonneg (by norm_num) (by linarith))⟩

/-- At the full order, `w_j ≤ 24 (1 + C_w) h²`. -/
lemma weightBound_top_le {Cw Cw' h ht : ℝ} (h1 : Cw' ≤ Cw) {q : ℕ} (hq : 1 ≤ q) (j : Fin 3 → ℕ)
    (hj : q ≤ multiIndexAbs j) : M4.weightBound Cw' ht h q j ≤ 24 * (1 + Cw) * h ^ 2 := by
  have hθ : M4.thetaIndex q j = 1 := by
    refine min_eq_right ?_
    rw [one_le_div₀ (by exact_mod_cast hq)]
    exact_mod_cast hj
  rw [M4.weightBound, hθ, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end QD.Column
