module

public import QD.Proofs.Inputchange.Lattice
public import QD.Lib.ExpConj
public import QD.Lib.Schur
public import QD.Lib.SupDist

/-!
# Proposition 12.3: exponential conjugation of site matrices and the decay of inverses

For a center `o` let `D_o = diag(e^{κ|x-o|_∞})` and `D_o' = D_o⁻¹`. If the entries of `B` decay like `K e^{-β|x-y|_∞}` and
`2κ ≤ β`, then `D_o B D_o' - B` is small in operator norm, uniformly in `o` (`norm_conj_sub_le`). If moreover `A⁻¹` is bounded
and `D_o A D_o' - A` is small for every `o`, the entries of `A⁻¹` decay like `2‖A⁻¹‖ e^{-κ|x-y|_∞}` (`inv_entry_le`). This is the
exponential conjugation of the proof of Proposition 12.3, applied in Step 1 to the inverse Jacobian
`𝓘 = (1 - τ X⁺⁺ S)⁻¹` and in Step 3 to the two inverses of the transfer; it replaces the band approximations of the paper
by entrywise exponential bounds.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The weight `D_o = diag(e^{κ|x-o|_∞})`. -/
noncomputable def wt (κ : ℝ) (o : Λ) : Matrix Λ Λ ℂ :=
  Matrix.diagonal fun x => ((Real.exp (κ * supDist x.1 o.1) : ℝ) : ℂ)

/-- The inverse weight `D_o' = diag(e^{-κ|x-o|_∞})`. -/
noncomputable def wt' (κ : ℝ) (o : Λ) : Matrix Λ Λ ℂ :=
  Matrix.diagonal fun x => ((Real.exp (-(κ * supDist x.1 o.1)) : ℝ) : ℂ)

lemma wt_eq (κ : ℝ) (o : Λ) : wt κ o = Matrix.diagonal fun x => ((Real.exp (κ * supDist x.1 o.1) : ℝ) : ℂ) := by
  rw [wt]

lemma wt_mul_wt' (κ : ℝ) (o : Λ) : wt κ o * wt' κ o = 1 := by
  rw [wt, wt', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

lemma conj_apply (κ : ℝ) (o : Λ) (B : Matrix Λ Λ ℂ) (x y : Λ) :
    (wt κ o * B * wt' κ o) x y =
      ((Real.exp (κ * supDist x.1 o.1 - κ * supDist y.1 o.1) : ℝ) : ℂ) * B x y := by
  rw [wt, wt', Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
  ring

/-- The entries of an inverse whose conjugation defects are small decay exponentially. -/
lemma inv_entry_le {A : Matrix Λ Λ ℂ} {b κ : ℝ} (hA : IsUnit A) (hb : 0 < b) (hinv : ‖A⁻¹‖ ≤ b)
    (hconj : ∀ o, ‖wt κ o * A * wt' κ o - A‖ ≤ 1 / (2 * b)) (x y : Λ) :
    ‖A⁻¹ x y‖ ≤ 2 * b * Real.exp (-(κ * supDist x.1 y.1)) := by
  have h := QD.Lib.ExpConj.norm_conj_inv_le A (wt κ y) (wt' κ y) b hA (wt_mul_wt' κ y) hb (hconj y) hinv
  have he := (QD.Lib.Walk.norm_entry_le_norm _ x y).trans h
  rw [conj_apply, QD.Lib.Walk.supDist_self, Nat.cast_zero, mul_zero, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at he
  have e : Real.exp (-(κ * supDist x.1 y.1)) * Real.exp (κ * supDist x.1 y.1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ‖A⁻¹ x y‖ = Real.exp (-(κ * supDist x.1 y.1)) * (Real.exp (κ * supDist x.1 y.1) * ‖A⁻¹ x y‖) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (-(κ * supDist x.1 y.1)) * (2 * b) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = 2 * b * Real.exp (-(κ * supDist x.1 y.1)) := mul_comm _ _

/-- The absolute row sums of a matrix with exponentially decaying entries. -/
lemma row_sum_le {A : Matrix Λ Λ ℂ} {K κ : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hA : ∀ x y, ‖A x y‖ ≤ K * Real.exp (-(κ * supDist x.1 y.1))) (r : ℕ) (x : Λ) :
    ∑ y, ‖A x y‖ ≤ K * (((2 * r + 1) ^ 3 : ℕ) + Fintype.card Λ * Real.exp (-(κ * r))) := by
  refine (Finset.sum_le_sum fun y _ => hA x y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_exp_le x.1 hκ r) hK

end QD.Inputchange
