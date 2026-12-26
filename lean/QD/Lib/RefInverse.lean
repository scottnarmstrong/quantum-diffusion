module

public import QD.Lib.RealFactors
public import QD.Lib.Approx

/-!
# Library: the reference inverse ((14.35)) and perturbation of inverses

§14.15: "The inverse bounds follow by perturbing (14.35) and the repeated
inverse, since `τ‖X⁺ - K⁺‖ = o_M(1)`". At a real energy `|msc| = 1` (`walkLambda_opp`), so `K⁺ = (1 - sS)⁻¹` and
`1 + τK⁺(1 - S) = K⁺((1 + τ) - S)`, whose inverse `((1 + τ) - S)⁻¹(1 - sS) = 1 - τ((1 + τ) - S)⁻¹(1 - S)` has norm at most `3`
(`ref_inverse`); a matrix within `e` of one with a left inverse of norm at most `b`, `be ≤ 1/2`, is invertible with inverse
of norm at most `2b` (`isUnit_and_norm_inv_le_of_near`).

Moved unchanged from the work of `M9EventClaim` (`QD.Proofs.M9EventClaim.Perturb`), for `M9EventClaim` and Lemma 14.18.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.RefInverse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix near one with a bounded left inverse is invertible. -/
lemma isUnit_of_near {A B Bi : Matrix n n ℂ} {b e : ℝ} (hB : Bi * B = 1) (hBi : ‖Bi‖ ≤ b) (he : ‖B - A‖ ≤ e)
    (hbe : b * e ≤ 1 / 2) : IsUnit A := by
  have h1 : Bi * A = 1 - Bi * (B - A) := by
    rw [Matrix.mul_sub, hB]
    abel
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hBi
  have h2 : ‖Bi * (B - A)‖ < 1 :=
    lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul hBi he (norm_nonneg _) hb0)) (by linarith)
  have h3 : IsUnit (Bi * A) := by
    rw [h1]
    exact isUnit_one_sub_of_norm_lt_one h2
  rw [Matrix.isUnit_iff_isUnit_det] at h3 ⊢
  rw [Matrix.det_mul] at h3
  exact isUnit_of_mul_isUnit_right h3

/-- Invertibility and the bound `2b` of the inverse of a perturbation. -/
lemma isUnit_and_norm_inv_le_of_near {A B Bi : Matrix n n ℂ} {b e : ℝ} (hB : Bi * B = 1) (hBi : ‖Bi‖ ≤ b)
    (he : ‖B - A‖ ≤ e) (hbe : b * e ≤ 1 / 2) : IsUnit A ∧ ‖A⁻¹‖ ≤ 2 * b := by
  have hA := isUnit_of_near hB hBi he hbe
  exact ⟨hA, QD.Lib.RealFactors.norm_inv_le_of_near hA hB hBi he hbe⟩

/-- **The reference inverse**: `1 + τ(1 - sS)⁻¹(1 - S)`, `τ = 1 - s`, has a left inverse of norm at most `3`. -/
lemma ref_inverse {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ Bi : Matrix n n ℂ,
      Bi * (1 + ((1 - s : ℝ) : ℂ) • (((1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S)⁻¹ * (1 - cplx S))) = 1 ∧
        ‖Bi‖ ≤ 3 := by
  set τ : ℝ := 1 - s with hτdef
  have hτ : 0 < τ := by rw [hτdef]; linarith
  set P : Matrix n n ℂ := (1 : ℂ) • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S with hP
  have hsS : ‖(s : ℂ) • cplx S‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hS hs0).trans (mul_one _).le
  have hPu : IsUnit P := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hsS (by rw [norm_one]; exact hs1)).1
  have ha : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hBu, hBn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS (by rw [ha]; linarith)
  rw [ha, add_sub_cancel_left] at hBn
  set B : Matrix n n ℂ := ((1 + τ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - cplx S with hB
  have hPB : P + (τ : ℂ) • (1 - cplx S) = B := by
    rw [hP, hB, hτdef]
    push_cast
    module
  have hPd := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  have hBd := (Matrix.isUnit_iff_isUnit_det _).1 hBu
  have hA0 : 1 + (τ : ℂ) • (P⁻¹ * (1 - cplx S)) = P⁻¹ * B := by
    rw [← hPB, Matrix.mul_add, Matrix.nonsing_inv_mul _ hPd, Matrix.mul_smul]
  refine ⟨B⁻¹ * P, ?_, ?_⟩
  · rw [hA0, Matrix.mul_assoc, ← Matrix.mul_assoc P, Matrix.mul_nonsing_inv _ hPd, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hBd]
  · have e : B⁻¹ * P = 1 - (τ : ℂ) • (B⁻¹ * (1 - cplx S)) := by
      have hP' : P = B - (τ : ℂ) • (1 - cplx S) := by rw [← hPB, add_sub_cancel_right]
      rw [hP', Matrix.mul_sub, Matrix.nonsing_inv_mul _ hBd, Matrix.mul_smul]
    rw [e]
    have h1S : ‖1 - cplx S‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have := QD.Lib.Approx.norm_one_le (n := n)
      linarith
    have h2 : ‖(τ : ℂ) • (B⁻¹ * (1 - cplx S))‖ ≤ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      have h3 : ‖B⁻¹ * (1 - cplx S)‖ ≤ τ⁻¹ * 2 :=
        (norm_mul_le _ _).trans (mul_le_mul hBn h1S (norm_nonneg _) (inv_nonneg.2 hτ.le))
      calc τ * ‖B⁻¹ * (1 - cplx S)‖ ≤ τ * (τ⁻¹ * 2) := mul_le_mul_of_nonneg_left h3 hτ.le
        _ = 2 := by field_simp
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := n)
    linarith

/-- At a real energy in the closed band `λ(msc, conj msc) = 1`. -/
lemma walkLambda_opp {E : ℝ} (hE : E ^ 2 ≤ 4) : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
  rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE]
  simp

end QD.Lib.RefInverse
