module

public import QD.Statements.M5.M5FreshClaim
public import QD.Statements.M5.M5ImaginaryClaim
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Text claim `M5FreshClaim`: the form (9.13) by Schur complementation; multiaffine minors

§9.3. The selected diagonal entries do not enter the blocks of `H'` which meet the exterior, so the
Schur formula of `M5ImaginaryClaim` gives `𝒦(x) = diag(x) + 𝒦(0)`. A variable occurs in one row only of the matrix being
inverted,
so every minor has degree at most one in it.
-/

public section

open scoped Matrix ComplexOrder

namespace QD.M5FreshClaim

/-- The degree of a determinant in one variable is at most the sum over the rows of the bounds for the entries. -/
private lemma degreeOf_det_le {n κ : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial κ ℂ)) (a : κ)
    (b : n → ℕ) (h : ∀ i j, MvPolynomial.degreeOf a (M i j) ≤ b i) :
    MvPolynomial.degreeOf a M.det ≤ ∑ i, b i := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hsign : MvPolynomial.degreeOf a ((Equiv.Perm.sign τ : ℤ) : MvPolynomial κ ℂ) = 0 := by
    rw [← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial κ ℂ), MvPolynomial.degreeOf_C]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [hsign, zero_add, ← Equiv.sum_comp τ b]
  exact (MvPolynomial.degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum fun i _ => h (τ i) i)

/-- Every minor of `B` plus the diagonal of the variables of the coordinates `A` is a multiaffine polynomial. -/
private lemma exists_multiaffine_minor {ι : Type*} [DecidableEq ι] (B : Matrix ι ι ℂ) (A : Finset ι) {k : ℕ}
    (r c : Fin k ↪ ι) : ∃ P : MvPolynomial A ℂ, IsMultiaffine P ∧ ∀ x : A → ℝ,
      MvPolynomial.eval (fun a => ((x a : ℝ) : ℂ)) P =
        ((B + Matrix.diagonal fun i => if h : i ∈ A then ((x ⟨i, h⟩ : ℝ) : ℂ) else 0).submatrix r c).det := by
  let M : Matrix ι ι (MvPolynomial A ℂ) :=
    B.map MvPolynomial.C + Matrix.diagonal fun i => if h : i ∈ A then MvPolynomial.X ⟨i, h⟩ else 0
  refine ⟨(M.submatrix r c).det, fun m hm a => ?_, fun x => ?_⟩
  · refine MvPolynomial.degreeOf_le_iff.1 ?_ m hm
    refine (degreeOf_det_le _ a (fun i => if r i = a.1 then 1 else 0) fun i j => ?_).trans ?_
    · simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _) ?_)
      split_ifs with h1 h2 h3 h3
      · have : (⟨r i, h2⟩ : A) = a := Subtype.ext h3
        rw [this, MvPolynomial.degreeOf_X_self]
      · have : a ≠ (⟨r i, h2⟩ : A) := fun h => h3 (congrArg Subtype.val h).symm
        rw [MvPolynomial.degreeOf_X_of_ne this]
      all_goals
        rw [MvPolynomial.degreeOf_zero]
        try exact Nat.zero_le _
    · rw [← Finset.card_filter]
      refine Finset.card_le_one.2 fun i hi j hj => r.injective ?_
      rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
  · rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.diagonal_apply, map_add, MvPolynomial.eval_C]
    congr 1
    split_ifs <;> simp

/-- **Text claim `M5FreshClaim`**: the compression of the resolvent to the selected coordinates has the form
`(diag(x) + Ψ)⁻¹`
with `Im Ψ ⪯ 0`, and every minor of `H' - z` is multiaffine in `x`. -/
theorem proof : QD.M5ImaginaryClaim.Stmt → QD.M5FreshClaim.Stmt := by
  intro himag ι _ _ H₀ hH₀ A _ z hz H
  have hH : ∀ x : A → ℝ, (H x).IsHermitian := by
    intro x
    refine hH₀.add (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  constructor
  · obtain ⟨-, -, -, -, hΓ, -⟩ := himag.1 ι H₀ hH₀ z hz A
    refine ⟨compressionInverse H₀ z A, ?_, fun x => ?_⟩
    · have h1 := hΓ.add ((Matrix.PosSemidef.one (n := A) (R := ℂ)).smul
        (Complex.zero_le_real.2 hz.le : (0 : ℂ) ≤ ((z.im : ℝ) : ℂ)))
      rwa [sub_add_cancel] at h1
    obtain ⟨-, -, hunit, hschur, -⟩ := himag.1 ι (H x) (hH x) z hz A
    obtain ⟨-, -, -, hschur₀, -⟩ := himag.1 ι H₀ hH₀ z hz A
    refine ⟨hunit, ?_⟩
    have hA : compress (H x) A = compress H₀ A + Matrix.diagonal (fun a => ((x a : ℝ) : ℂ)) := by
      ext i j
      simp only [H, compress, rectBlock, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Subtype.coe_inj]
      split_ifs <;> simp_all
    have hout : ∀ i j : ι, ¬ (i ∈ A ∧ j ∈ A) → H x i j = H₀ i j := by
      intro i j hij
      simp only [H, Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with h1 h2
      · subst h1
        exact absurd ⟨h2, h2⟩ hij
      all_goals exact add_zero _
    have hAc : rectBlock (H x) A Aᶜ = rectBlock H₀ A Aᶜ := by
      ext i j
      exact hout _ _ fun h => Finset.mem_compl.1 j.2 h.2
    have hcA : rectBlock (H x) Aᶜ A = rectBlock H₀ Aᶜ A := by
      ext i j
      exact hout _ _ fun h => Finset.mem_compl.1 i.2 h.1
    have hcc : deletedResolvent (H x) z A = deletedResolvent H₀ z A := by
      have : compress (H x) Aᶜ = compress H₀ Aᶜ := by
        ext i j
        exact hout _ _ fun h => Finset.mem_compl.1 i.2 h.1
      rw [deletedResolvent, this, deletedResolvent]
    change compressionInverse (H x) z A = _
    rw [hschur, hschur₀, hA, hAc, hcA, hcc]
    abel
  · intro k r c
    obtain ⟨P, hP, heval⟩ := exists_multiaffine_minor (H₀ - z • (1 : Matrix ι ι ℂ)) A r c
    refine ⟨P, hP, fun x => ?_⟩
    rw [heval x]
    congr 2
    simp only [H]
    abel

end QD.M5FreshClaim
