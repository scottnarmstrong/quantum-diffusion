module

public import QD.Defs.M1.Matrices
public import QD.Defs.M2.Displacement
public import QD.Defs.M3.Columns
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Lib.Displacement

/-!
# Lemma 8.13: column weights and operator norms of displaced matrices

Source: proof of Lemma 8.13.
-/

public section

open scoped Matrix

open QD.Lib

namespace QD.M4Columns

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma columnWeight_nonneg {σ : Type*} [Fintype σ] [DecidableEq σ] (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ)
    (ψ : Fin M → ℂ) (x : σ) : 0 ≤ M3.columnWeight G x₀ ψ x :=
  by
  rw [M3.columnWeight, M3.euclidNormSq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma columnWeight_le_opNorm {σ : Type*} [Fintype σ] [DecidableEq σ] (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ)
    (ψ : Fin M → ℂ) (hψ : M3.IsUnitVec ψ) (x : σ) : M3.columnWeight G x₀ ψ x ≤ matOpNorm (block G x x₀) ^ 2 := by
  have h1 : ‖WithLp.toLp 2 ψ‖ = 1 := by
    have h := euclidNormSq_eq ψ
    rw [hψ] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← h, one_pow])
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) (block G x x₀)).le_opNorm (WithLp.toLp 2 ψ)
  rw [Matrix.toEuclideanCLM_toLp, h1, mul_one] at h
  rw [M3.columnWeight, euclidNormSq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma matOpNorm_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    matOpNorm Aᴴ = matOpNorm A := by
  rw [matOpNorm, matOpNorm, ← Matrix.star_eq_conjTranspose, map_star]
  exact norm_star (Matrix.toEuclideanCLM (𝕜 := ℂ) A)

lemma matOpNorm_neg_one_pow_smul {n : Type*} [Fintype n] [DecidableEq n] (j : ℕ) (A : Matrix n n ℂ) :
    matOpNorm ((-1 : ℂ) ^ j • A) = matOpNorm A := by
  rw [matOpNorm, matOpNorm, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

lemma euclidNormSq_ofReal_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℂ) :
    M3.euclidNormSq ((c : ℂ) • v) = c ^ 2 * M3.euclidNormSq v := by
  rw [euclidNormSq_eq, euclidNormSq_eq, WithLp.toLp_smul, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The norm of `Z P_{x₀}` is bounded by the columns of `Z` through unit vectors at `x₀`. -/
lemma matOpNorm_mul_siteProj_le {σ : Type*} [Fintype σ] [DecidableEq σ] (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x₀ : σ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → ∑ x, M3.columnWeight Z x₀ ψ x ≤ C ^ 2) :
    matOpNorm (Z * siteProj M x₀) ≤ C := by
  have hcol : ∀ φ : Fin M → ℂ, ∑ x, M3.euclidNormSq (block Z x x₀ *ᵥ φ) ≤ C ^ 2 * M3.euclidNormSq φ := by
    intro φ
    set r : ℝ := ‖WithLp.toLp 2 φ‖ with hr
    have hφ : M3.euclidNormSq φ = r ^ 2 := euclidNormSq_eq φ
    rcases eq_or_ne r 0 with h0 | h0
    · have : φ = 0 := by
        rw [hr, norm_eq_zero] at h0
        exact congrArg WithLp.ofLp h0
      subst this
      simp [M3.euclidNormSq]
    have hu : M3.IsUnitVec (((r⁻¹ : ℝ) : ℂ) • φ) := by
      rw [M3.IsUnitVec, euclidNormSq_ofReal_smul, hφ, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0)]
    have := h _ hu
    simp only [M3.columnWeight, Matrix.mulVec_smul, euclidNormSq_ofReal_smul, ← Finset.mul_sum, inv_pow] at this
    rw [inv_mul_le_iff₀ (by positivity)] at this
    rw [hφ, mul_comm]
    exact this
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 ?_
  set φ : Fin M → ℂ := fun b => v (x₀, b) with hφ
  have happ : ∀ (x : σ) (a : Fin M), (Matrix.toEuclideanCLM (𝕜 := ℂ) (Z * siteProj M x₀) v) (x, a) =
      (block Z x x₀ *ᵥ φ) a := by
    intro x a
    change ((Z * siteProj M x₀) *ᵥ WithLp.ofLp v) (x, a) = _
    rw [← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, siteProj, Matrix.diagonal_apply, block, hφ, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Z * siteProj M x₀) v‖ ^ 2 =
      ∑ x, M3.euclidNormSq (block Z x x₀ *ᵥ φ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by rw [happ]
  have hR : M3.euclidNormSq φ ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun x : σ => ∑ b : Fin M, ‖v (x, b)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x₀)
  rw [hL, mul_pow]
  exact le_trans (hcol φ) (mul_le_mul_of_nonneg_left hR (sq_nonneg _))

end QD.M4Columns
