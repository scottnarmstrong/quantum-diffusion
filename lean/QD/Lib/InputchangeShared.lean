module

public import QD.Defs.M1.Walk
public import QD.Defs.M1.Shifted
public import QD.Defs.Setting.Inputs
public import QD.Lib.SolvesConj

/-!
# Library: three small facts shared by Proposition 12.3 and other proofs

* `isRangeOne_add`: a sum of matrices of range one has range one.
* `boxMean_sub_im_le`: the cell mean square of `Im g - Im m` is at most the square of the root mean square of `g - m`.
* `res_conjTranspose`: `G(z)^* = G(z̄)` for the conjugate trace field and a Hermitian input.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.InputchangeShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma isRangeOne_add {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : IsRangeOne A) (hB : IsRangeOne B) :
    IsRangeOne (A + B) := by
  intro u v huv hnb
  have e : block (A + B) u v = block A u v + block B u v := rfl
  rw [e, hA u v huv hnb, hB u v huv hnb, add_zero]

/-- The cell mean square of `Im g - Im m` is at most the square of the root mean square of `g - m`. -/
lemma boxMean_sub_im_le {Q : Finset (Fin 3 → ℤ)} {g : Λ → ℂ} {m : ℂ} {μ : ℝ} (h : rmsDeviation Q g m ≤ μ) :
    boxMean Q (fun z => ‖(((g z).im : ℝ) : ℂ) - ((m.im : ℝ) : ℂ)‖ ^ 2) ≤ μ ^ 2 := by
  have hsq : boxMean Q (fun x => ‖g x - m‖ ^ 2) ≤ μ ^ 2 := by
    unfold rmsDeviation at h
    exact (Real.sqrt_le_iff.1 h).2
  refine le_trans ?_ hsq
  unfold boxMean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2

/-- The adjoint of a shifted resolvent is the shifted resolvent at the conjugate parameter and trace field. -/
lemma res_conjTranspose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) : (shiftedResolvent H S s z g)ᴴ = shiftedResolvent H S s (conj z) (fun x => conj (g x)) := by
  rw [shiftedResolvent, shiftedResolvent, Matrix.conjTranspose_nonsing_inv,
    QD.Lib.SolvesConj.shiftedArg_conjTranspose S s H hH z g]

end QD.Lib.InputchangeShared
