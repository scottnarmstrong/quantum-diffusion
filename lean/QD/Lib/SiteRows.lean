module

public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: rows and site blocks of orbital matrices

`sum_norm_twoRes_le` is moved from the proof of Lemma 13.7 (`QD.M8Jump.sum_norm_twoRes_le`, `Proofs/M8Jump/Solve.lean`),
`norm_siteProj_compress_le` from the proof of Lemma 7.2 (`Proofs/M3Ward.lean`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.SiteRows

section rows

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The absolute row sum of `𝒳(Z, Z')`, by Cauchy-Schwarz in the normalized trace. -/
lemma sum_norm_twoRes_le (hM : 0 < M) (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ∑ y, ‖twoRes Z Z' x y‖ ≤ ‖siteProj M x * Z‖ * ‖Z' * siteProj M x‖ := by
  set A := siteProj M x * Z with hA
  set B := Z' * siteProj M x with hB
  have hrow : ∀ a : Fin M, ∑ y : Λ, ∑ b : Fin M, ‖Z (x, a) (y, b)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro a
    have h := Matrix.l2_opNorm_mulVec (Aᴴ) (EuclideanSpace.single (x, a) 1)
    rw [Matrix.l2_opNorm_conjTranspose, PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hA, siteProj, Matrix.conjTranspose_apply]
  have hcol : ∀ a : Fin M, ∑ y : Λ, ∑ b : Fin M, ‖Z' (y, b) (x, a)‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    intro a
    have h := Matrix.l2_opNorm_mulVec B (EuclideanSpace.single (x, a) 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hB, siteProj, Matrix.mul_diagonal]
  have hsum : ∀ (f : Λ → Fin M → Fin M → ℝ), ∑ y, ∑ a, ∑ b, f y a b = ∑ a, ∑ y, ∑ b, f y a b := fun _ => Finset.sum_comm
  have h2 : ∑ y : Λ, ∑ a : Fin M, ∑ b : Fin M, ‖Z (x, a) (y, b)‖ * ‖Z' (y, b) (x, a)‖ ≤ M * (‖A‖ * ‖B‖) := by
    rw [hsum]
    have e : (M : ℝ) * (‖A‖ * ‖B‖) = ∑ _a : Fin M, ‖A‖ * ‖B‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Fintype.sum_prod_type']
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun p : Λ × Fin M => ‖Z (x, a) p‖) fun p => ‖Z' p (x, a)‖).trans ?_
    refine mul_le_mul (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩) (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩)
      (Real.sqrt_nonneg _) (norm_nonneg _)
    · exact (Fintype.sum_prod_type _).trans_le (hrow a)
    · exact (Fintype.sum_prod_type _).trans_le (hcol a)
  have h1 : ∀ y, ‖twoRes Z Z' x y‖ ≤ (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, ‖Z (x, a) (y, b)‖ * ‖Z' (y, b) (x, a)‖ := by
    intro y
    rw [twoRes, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_mul _ _).le))) (by positivity)
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum, inv_mul_le_iff₀ (by exact_mod_cast hM)]
  exact h2

end rows

section site

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- A compressed orbital matrix has at most the norm of the block. -/
lemma norm_siteProj_compress_le (x : σ) (A : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    ‖siteProj M x * A * siteProj M x‖ ≤ ‖block A x x‖ := by
  let J : Matrix (σ × Fin M) (Fin M) ℂ := Matrix.of fun p a => if p = (x, a) then 1 else 0
  have hJA : ∀ (B : Matrix (σ × Fin M) (σ × Fin M) ℂ) a q, (Jᴴ * B) a q = B (x, a) q := by
    intro B a q
    simp [J, Matrix.mul_apply, apply_ite (starRingEnd ℂ)]
  have hAJ : ∀ {l : Type} (B : Matrix l (σ × Fin M) ℂ) p a, (B * J) p a = B p (x, a) := by
    intro l B p a
    simp [J, Matrix.mul_apply]
  have hblock : Jᴴ * A * J = block A x x := by
    ext a b
    rw [hAJ, hJA]
    rfl
  have hP : siteProj M x = J * Jᴴ := by
    ext p q
    have h : (J * Jᴴ) p q = ∑ a, if p = (x, a) then (if q = (x, a) then (1 : ℂ) else 0) else 0 := by
      simp only [J, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h1 : p = (x, a) <;> by_cases h2 : q = (x, a) <;> simp [h1, h2]
    rw [h, siteProj, Matrix.diagonal_apply]
    obtain ⟨y, b⟩ := p
    simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const_zero]
    by_cases hy : y = x
    · subst hy
      simp [eq_comm]
    · simp only [hy, ite_false, ite_self]
  have hJ : ‖J‖ ≤ 1 := by
    have h1 : Jᴴ * J = 1 := by
      ext a b
      rw [hAJ]
      simp [J, Matrix.one_apply, eq_comm, apply_ite (starRingEnd ℂ)]
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self J
    rw [h1] at h2
    have h3 : ‖(1 : Matrix (Fin M) (Fin M) ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg J]
  have heq : siteProj M x * A * siteProj M x = J * block A x x * Jᴴ := by
    rw [hP, ← hblock]
    simp only [Matrix.mul_assoc]
  rw [heq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_mul (Matrix.l2_opNorm_mul _ _) hJ (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) hJ

end site

end QD.Lib.SiteRows
