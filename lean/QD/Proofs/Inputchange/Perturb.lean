module

public import QD.Defs.M1.Shifted
public import QD.Lib.SiteRows
public import QD.Lib.SiteBounds
public import QD.Lib.SiteTrace
public import Mathlib.Topology.MetricSpace.Contracting
public import QD.Lib.Approx
public import QD.Lib.ResidualBox.Decomp
public import QD.Lib.M8Shared

/-!
# Proposition 12.3: the solution for a perturbed input (Step 1)

The paper follows the solution along the segment of inputs by the implicit function theorem and integrates the bounds
(12.7) on its derivatives. Here the end point is reached in one step: for a base input `H` with a solution `g`, the
trial field `g + b` for the input `H + E` is a fixed point of `b ↦ b - 𝓘 (g + b - ⟨G(b)⟩)` with the frozen inverse Jacobian
`𝓘 = (1 - τ X⁺⁺ S)⁻¹` of the base and `G(b) = shiftedResolvent (H + E) S s z (g + b)`. Its Lipschitz constant in the sup norm is
`τ ‖𝓘‖_{∞→∞} ‖𝒳(G(b), G(b')) - X⁺⁺‖_{∞→∞}` (`siteTrace_mul_orbDiag_mul`, the row sums of `𝒳` by Cauchy-Schwarz,
`QD.Lib.SiteRows.sum_norm_twoRes_le`), which is small when `‖E‖` is. The fixed point solves the shifted equation at `H + E`
(`exists_perturbed`), with explicit bounds for `b` and for the change of the resolvent.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The inverse of a small perturbation: `A + D` is invertible, `‖(A + D)⁻¹‖ ≤ 2N` and the resolvent identity. -/
lemma inv_add_facts {n : Type*} [Fintype n] [DecidableEq n] (A D : Matrix n n ℂ) (hA : IsUnit A) {N u : ℝ}
    (hN : ‖A⁻¹‖ ≤ N) (hD : ‖D‖ ≤ u) (huN : u * N ≤ 1 / 2) :
    IsUnit (A + D) ∧ ‖(A + D)⁻¹‖ ≤ 2 * N ∧ (A + D)⁻¹ - A⁻¹ = -((A + D)⁻¹ * D * A⁻¹) ∧
      ‖(A + D)⁻¹ - A⁻¹‖ ≤ 2 * N ^ 2 * u := by
  have hA' := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hD
  have h1 : ‖A⁻¹ * D‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hN hD (norm_nonneg _) hN0).trans (by linarith))
  have hU : IsUnit (1 + A⁻¹ * D) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(A⁻¹ * D)) (by rw [norm_neg]; linarith)
    rwa [sub_neg_eq_add] at h
  have e : A + D = A * (1 + A⁻¹ * D) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA', Matrix.one_mul]
  have hAD : IsUnit (A + D) := e ▸ hA.mul hU
  have hAD' := (Matrix.isUnit_iff_isUnit_det _).1 hAD
  have e2 : (A + D)⁻¹ - A⁻¹ = -((A + D)⁻¹ * D * A⁻¹) := by
    have e3 : (A + D)⁻¹ * (A - (A + D)) * A⁻¹ = (A + D)⁻¹ - A⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA', Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hAD', Matrix.one_mul]
    rw [← e3, show A - (A + D) = -D by abel, Matrix.mul_neg, Matrix.neg_mul]
  set B := (A + D)⁻¹ with hB
  have hBD : ‖B * D * A⁻¹‖ ≤ ‖B‖ * (u * N) := by
    refine (norm_mul_le _ _).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) hN (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hu0)
  have hBn : ‖B‖ ≤ 2 * N := by
    have h3 : B = A⁻¹ - B * D * A⁻¹ := by rw [← neg_neg (B * D * A⁻¹), ← e2]; abel
    have h4 : ‖B‖ ≤ N + ‖B‖ * (u * N) := by
      calc ‖B‖ = ‖A⁻¹ - B * D * A⁻¹‖ := by rw [← h3]
        _ ≤ ‖A⁻¹‖ + ‖B * D * A⁻¹‖ := norm_sub_le _ _
        _ ≤ N + ‖B‖ * (u * N) := add_le_add hN hBD
    nlinarith [norm_nonneg B]
  refine ⟨hAD, hBn, e2, ?_⟩
  rw [e2, norm_neg]
  refine hBD.trans ?_
  calc ‖B‖ * (u * N) ≤ 2 * N * (u * N) := mul_le_mul_of_nonneg_right hBn (mul_nonneg hu0 hN0)
    _ = 2 * N ^ 2 * u := by ring

/-- The diagonal of a site function has norm at most its sup norm. -/
lemma norm_orbDiag_le (f : Λ → ℂ) : ‖(orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ ‖f‖ := by
  rw [orbDiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun p => norm_le_pi_norm f p.1

/-- A stochastic matrix does not increase the sup norm. -/
lemma norm_cplx_mulVec_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) (b : Λ → ℂ) :
    ‖cplx S *ᵥ b‖ ≤ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun x => ?_
  calc ‖(cplx S *ᵥ b) x‖ = ‖∑ y, (S x y : ℂ) * b y‖ := rfl
    _ ≤ ∑ y, S x y * ‖b‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0 x y)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b y) (hS0 x y)
    _ = ‖b‖ := by rw [← Finset.sum_mul, hS1, one_mul]

/-- A matrix with absolute row sums at most `K` maps the sup norm by at most `K`. -/
lemma norm_mulVec_le_rows (A : Matrix Λ Λ ℂ) {K : ℝ} (hK : ∀ x, ∑ y, ‖A x y‖ ≤ K) (v : Λ → ℂ) :
    ‖A *ᵥ v‖ ≤ K * ‖v‖ := by
  have hK0 : 0 ≤ K ∨ IsEmpty Λ := by
    rcases isEmpty_or_nonempty Λ with h | h
    · exact Or.inr h
    · obtain ⟨x⟩ := h
      exact Or.inl ((Finset.sum_nonneg fun y _ => norm_nonneg _).trans (hK x))
  rcases hK0 with hK0 | hE
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg v))).2 fun x => ?_
    calc ‖(A *ᵥ v) x‖ ≤ ∑ y, ‖A x y‖ * ‖v‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v y) (norm_nonneg _)
      _ ≤ K * ‖v‖ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  · rw [Subsingleton.elim (A *ᵥ v) 0, norm_zero]
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv, norm_zero, mul_zero]

/-- The absolute row sums of `𝒳(Z, Z')` are at most `‖Z‖ ‖Z'‖`. -/
lemma row_twoRes_le (hM : 0 < M) (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ∑ y, ‖twoRes Z Z' x y‖ ≤ ‖Z‖ * ‖Z'‖ := by
  refine (QD.Lib.SiteRows.sum_norm_twoRes_le hM Z Z' x).trans
    (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (QD.Lib.M8Shared.norm_siteProj_le x) (norm_nonneg _)).trans_eq
      (one_mul _))
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (QD.Lib.M8Shared.norm_siteProj_le x) (norm_nonneg _)).trans_eq
      (mul_one _))

/-- The trial argument at the input `H + E` and the field `g + b`. -/
lemma shiftedArg_add (H E : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g b : Λ → ℂ) :
    shiftedArg (H + E) S s z (g + b) =
      shiftedArg H S s z g + (E - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ b)) := by
  rw [shiftedArg, shiftedArg, Matrix.mulVec_add, QD.Lib.ResidualBox.orbDiag_add, smul_add]
  abel

end QD.Inputchange
