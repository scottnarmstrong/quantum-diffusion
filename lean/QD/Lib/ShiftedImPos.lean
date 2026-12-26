module

public import QD.Defs.M1.Shifted

/-!
# Library: positivity of the imaginary part of the trace field
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.ShiftedImPos

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- If `Im z + τ (S Im g) > 0` at every site, then a solution of the shifted equation has `Im g > 0`. -/
lemma im_pos_of_solvesShifted {H' : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H'.IsHermitian) (hM : 0 < M)
    {S : Matrix σ σ ℝ} {s : ℝ} {z : ℂ} {g : σ → ℂ} (hg : SolvesShifted H' S s z g)
    (hd : ∀ x, 0 < z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x) (x : σ) : 0 < (g x).im := by
  set A := shiftedArg H' S s z g with hA
  have key : ∀ p, 0 < (A⁻¹ p p).im := by
    intro p
    set w : σ × Fin M → ℂ := A⁻¹ *ᵥ Pi.single p 1 with hw
    have hAw : A *ᵥ w = Pi.single p 1 := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.1),
        Matrix.one_mulVec]
    have hwp : w p = A⁻¹ p p := by rw [hw, Matrix.mulVec_single_one, Matrix.col_apply]
    set d : σ × Fin M → ℂ := fun q => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) q.1 with hdd
    have hdim : ∀ q, (d q).im = z.im + (1 - s) * (S *ᵥ fun y => (g y).im) q.1 := by
      intro q
      have him : ((cplx S *ᵥ g) q.1).im = (S *ᵥ fun y => (g y).im) q.1 := by
        simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
      simp only [hdd, Complex.add_im, Complex.im_ofReal_mul, him]
    have hsplit : A = H' - Matrix.diagonal d := by
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp [hA, shiftedArg, orbDiag, hdd, sub_sub]
      · simp [hA, shiftedArg, orbDiag, hab]
    have h1 : star w ⬝ᵥ (A *ᵥ w) = conj (A⁻¹ p p) := by
      rw [hAw, dotProduct_single, mul_one, Pi.star_apply, hwp, Complex.star_def]
    have h2 : star w ⬝ᵥ (A *ᵥ w) = star w ⬝ᵥ (H' *ᵥ w) - ∑ q, d q * (Complex.normSq (w q) : ℂ) := by
      rw [hsplit, Matrix.sub_mulVec, dotProduct_sub]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      ring
    have h0 : (star w ⬝ᵥ (H' *ᵥ w)).im = 0 := hH.im_star_dotProduct_mulVec_self w
    have h3 : (A⁻¹ p p).im = ∑ q, (d q).im * Complex.normSq (w q) := by
      have := congrArg Complex.im (h1.symm.trans h2)
      simpa only [Complex.conj_im, Complex.sub_im, h0, zero_sub, neg_inj, Complex.im_sum, Complex.im_mul_ofReal]
        using this
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, Matrix.mulVec_zero] at hAw
      have := congrFun hAw p
      simp at this
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hw0
    have hpos : ∀ r, 0 < (d r).im := fun r => by
      rw [hdim]
      exact hd r.1
    rw [h3]
    exact Finset.sum_pos' (fun r _ => mul_nonneg (hpos r).le (Complex.normSq_nonneg _))
      ⟨q, Finset.mem_univ _, mul_pos (hpos q) (Complex.normSq_pos.mpr hq)⟩
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have htr : g x = (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : Fin M, A⁻¹ (x, a) (x, a) := by
    rw [hg.2 x, Complex.ofReal_inv, Complex.ofReal_natCast]
    rfl
  rw [htr, Complex.im_ofReal_mul, Complex.im_sum]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) (Finset.sum_pos (fun a _ => key (x, a)) Finset.univ_nonempty)

end QD.Lib.ShiftedImPos
