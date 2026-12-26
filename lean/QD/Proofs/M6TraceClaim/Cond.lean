module

public import QD.Proofs.M6TraceClaim.Good
public import QD.Defs.M1.Shifted

/-!
# `M6TraceClaim`: a solution of the conditions is the branch of the paper, and it is unique
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6TraceClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A solution of the conditions is the upper solution, respectively the positive branch, and `G`, `J` are the resolvent and
the inverse Jacobian. -/
lemma Data.Cond.spec (P : Data Λ M) {t : ℝ} {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J : Matrix Λ Λ ℂ} (h : P.Cond t H' g G J) (E : ℝ)
    (hre : P.z.re = E) (him : 0 ≤ P.z.im) (hc : 0 < P.c) (hlen : 0 < P.len t) (ht : t ≤ 1) (ht1 : P.z.im = 0 → t < 1) :
    G = shiftedResolvent H' P.S t P.z g ∧ J = traceSolve P.S t G ∧ SolvesShifted H' P.S t P.z g ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx P.S)) ∧
      (if 0 < P.z.im then IsUpperSolution H' P.S t P.z g else IsPositiveBranch H' P.S t E g) := by
  have hG : G = shiftedResolvent H' P.S t P.z g := (Matrix.inv_eq_right_inv h.inv).symm
  have hJ : J = traceSolve P.S t G := (Matrix.inv_eq_right_inv h.invJ).symm
  have hU : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx P.S)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h.invJ)
  have hsol : SolvesShifted H' P.S t P.z g :=
    ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h.inv), fun x => hG ▸ h.solves x⟩
  refine ⟨hG, hJ, hsol, hU, ?_⟩
  split_ifs with hη
  · exact ⟨hη, hsol, h.upper hη⟩
  · have h0 : P.z.im = 0 := le_antisymm (not_lt.1 hη) him
    have hz : P.z = (E : ℂ) := Complex.ext hre h0
    have htl := ht1 h0
    refine ⟨htl, hz ▸ hsol, fun x => ?_, ?_⟩
    · have h1 := h.floor x
      rw [h0, zero_add] at h1
      have h2 : 0 < P.c * (P.len t ^ 2)⁻¹ := mul_pos hc (inv_pos.2 (pow_pos hlen 2))
      exact pos_of_mul_pos_right (h2.trans_le h1) (sub_nonneg.2 ht)
    · rw [← hz, ← hG]
      exact hU

/-- Two solutions of the conditions at the same time and input have the same trace field, if the error `ε` is small. -/
lemma Data.Cond.unique (P : Data Λ M) (hM : 0 < M) (hSnorm : ‖cplx P.S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ P.S x y)
    (hS1 : ∀ x, ∑ y, P.S x y = 1) (him : 0 ≤ P.z.im) (hc : 0 < P.c) (hε : 0 ≤ P.ε)
    (hsmall : 4 * P.C ^ 2 / P.c * P.ε < 1) (hm : ∀ g : Λ → ℂ, (∀ x, ‖g x - P.m‖ ≤ P.ε) → ‖g‖ ≤ 2)
    {t : ℝ} (ht : t ≤ 1) (ht1 : P.z.im = 0 → t < 1) (hlen : P.len t ^ 2 = (1 - t + P.z.im)⁻¹)
    (hbase : 0 < 1 - t + P.z.im) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH' : H'.IsHermitian) {g g' : Λ → ℂ}
    {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {J J' : Matrix Λ Λ ℂ} (h : P.Cond t H' g G J)
    (h' : P.Cond t H' g' G' J') : g = g' := by
  have hlen2 : 0 < P.len t ^ 2 := by
    rw [hlen]
    exact inv_pos.2 hbase
  have hlen0 : 0 < P.len t := by
    refine Real.rpow_pos_of_pos ?_ _
    have := min_le_left t P.T
    have := min_le_right t P.T
    rcases min_cases t P.T with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [h1]
      exact hbase
    · rw [h1]
      linarith
  obtain ⟨hG, hJ, hsol, hU, -⟩ := h.spec P P.z.re rfl him hc hlen0 ht ht1
  obtain ⟨-, -, hsol', -, -⟩ := h'.spec P P.z.re rfl him hc hlen0 ht ht1
  have h2 : ∀ (f : Λ → ℂ), (∀ x, ‖f x - P.m‖ ≤ P.ε) → ∀ x, ‖f x‖ ≤ 2 := fun f hf x =>
    (norm_le_pi_norm f x).trans (hm f hf)
  refine QD.Lib.NearUnique.eq_of_solves hM P.S hSnorm hS0 hS1 H' hH' t P.z g g' hsol hsol' (P.c * (P.len t ^ 2)⁻¹) (P.C * P.len t ^ 2)
    P.C (2 * P.ε) (mul_pos hc (inv_pos.2 hlen2)) h.floor h'.floor (hG ▸ h.normG) (hG ▸ hU) (hG ▸ hJ ▸ h.normJ)
    (h2 g h.close) (h2 g' h'.close) (fun x => ?_) (mul_nonneg zero_le_two hε) ?_
  · have := norm_sub_le_norm_sub_add_norm_sub (g x) P.m (g' x)
    have h3 := h'.close x
    rw [norm_sub_rev] at h3
    linarith [h.close x]
  · have hτ : 0 ≤ 1 - t := sub_nonneg.2 ht
    have h3 : (1 - t) * P.len t ^ 2 ≤ 1 := by
      rw [hlen, ← div_eq_mul_inv, div_le_one hbase]
      linarith
    have h4 : 0 ≤ (1 - t) * P.len t ^ 2 := mul_nonneg hτ hlen2.le
    have e : P.C * ((1 - t) ^ 2 * (P.C * P.len t ^ 2) * (2 / (P.c * (P.len t ^ 2)⁻¹)) * (2 * P.ε)) =
        4 * P.C ^ 2 / P.c * P.ε * ((1 - t) * P.len t ^ 2) ^ 2 := by
      have := hlen0.ne'
      field_simp
      ring
    rw [e]
    refine lt_of_le_of_lt (mul_le_of_le_one_right ?_ (pow_le_one₀ h4 h3)) hsmall
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hc.le) hε

end QD.M6TraceClaim
