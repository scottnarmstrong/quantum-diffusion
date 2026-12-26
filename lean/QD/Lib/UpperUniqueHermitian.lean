module

public import QD.Lib.UpperUnique
public import QD.Lib.WardIdentity
public import QD.Lib.ShiftedArg
public import QD.Lib.SiteTrace
public import QD.Lib.OrbitalNorms
public import QD.Lib.Walk

/-!
# Library: the upper solution is unique for a Hermitian input on the walk (proof of Proposition 5.1)

The Ward identity gives the consequences used by the contraction of `QD.Lib.UpperUnique` for every Hermitian input and `M ≥ 1`.
-/

public section

open scoped Matrix ComplexOrder ComplexConjugate
open QD.Lib.UpperUnique

namespace QD.Lib.UpperUniqueHermitian

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Ward identity at every solution with positive height, for a Hermitian input and `M ≥ 1`. -/
lemma wardFacts_of_hermitian (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian)
    (S : Matrix Λ Λ ℝ) : WardFacts H' S := by
  intro t _ _ z _ g hg hw
  set w : Λ → ℝ := fun x => z.im + (1 - t) * (S *ᵥ fun y => (g y).im) x with hwdef
  set A := shiftedArg H' S t z g with hA
  set G := shiftedResolvent H' S t z g with hG
  have hGA : G = A⁻¹ := rfl
  have hward := QD.Lib.ward_matrix A w hg.1 (QD.Lib.ShiftedArg.arg_sub_conj H' hH S t z g)
  rw [← hGA] at hward
  have hGinv : G * A = 1 := by
    rw [hGA]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hg.1)
  have hdiag : ∀ (x : Λ) (a : Fin M), 0 < (G (x, a) (x, a)).im := by
    intro x a
    have h1 : matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) :=
      QD.Lib.matImPart_diag (block G x x) a
    have h2 : matImPart G (x, a) (x, a) = ((∑ j, w j.1 * ‖G (x, a) j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hward.2, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [orbDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
        Complex.mul_conj', mul_comm]
    have h3 : (G (x, a) (x, a)).im = ∑ j, w j.1 * ‖G (x, a) j‖ ^ 2 := Complex.ofReal_inj.1 (h1.symm.trans h2)
    have hrow : ∃ j, G (x, a) j ≠ 0 := by
      by_contra hc
      push Not at hc
      have := congrFun (congrFun hGinv (x, a)) (x, a)
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      simp [hc] at this
    obtain ⟨j, hj⟩ := hrow
    rw [h3]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k.1).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hw j.1) (pow_pos (norm_pos_iff.2 hj) 2)⟩
  have : NeZero M := ⟨hM.ne'⟩
  have htr : ∀ x, ((g x).im : ℂ) = siteTrace (matImPart G) x := by
    intro x
    have h1 : ∀ a, matImPart G (x, a) (x, a) = (((G (x, a) (x, a)).im : ℝ) : ℂ) := fun a =>
      QD.Lib.matImPart_diag (block G x x) a
    have h2 : (g x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
      rw [hg.2 x, siteTrace, ← hG, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
        Complex.im_sum]
    rw [h2, siteTrace]
    simp only [h1]
    push_cast
    rfl
  have hsq : ∀ x y : Λ, twoRes G Gᴴ x y = ((QD.Lib.Resolvent.blockSq G x y : ℝ) : ℂ) := fun x y =>
    QD.Lib.Resolvent.twoRes_conjTranspose G x y
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h2 : (g x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
      rw [hg.2 x, siteTrace, ← hG, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
        Complex.im_sum]
    rw [h2]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hM))
      (Finset.sum_pos (fun a _ => hdiag x a) Finset.univ_nonempty)
  · refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hM)) (Finset.sum_pos (fun a _ => ?_) Finset.univ_nonempty)
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, pow_pos (norm_pos_iff.2 fun h => ?_) 2⟩
    have := hdiag x a
    rw [h] at this
    exact lt_irrefl _ this
  · have h : ((g x).im : ℂ) = ∑ y, twoRes G Gᴴ x y * (w y : ℂ) := by
      rw [htr x, hward.2, QD.Lib.siteTrace_mul_orbDiag_mul]
      rfl
    simp only [hsq] at h
    exact_mod_cast h
  · have h : ((g x).im : ℂ) = ∑ y, twoRes G Gᴴ y x * (w y : ℂ) := by
      rw [htr x, hward.1, QD.Lib.siteTrace_mul_orbDiag_mul, QD.Lib.twoRes_swap G Gᴴ]
      rfl
    simp only [hsq] at h
    exact_mod_cast h

/-- The upper solution is unique, for a Hermitian input on the walk and `M ≥ 1`. -/
lemma upperSolution_unique (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {z : ℂ} {g g' : Λ → ℂ} (h : IsUpperSolution H' (walkMatrix cf Λ) t z g)
    (h' : IsUpperSolution H' (walkMatrix cf Λ) t z g') : g = g' :=
  upper_unique (QD.Lib.Walk.walkMatrix_nonneg hcf hdeg) (wardFacts_of_hermitian hM hH _) ht0 ht1 h.1 h.2.1 h.2.2
    h'.2.1 h'.2.2

end QD.Lib.UpperUniqueHermitian
