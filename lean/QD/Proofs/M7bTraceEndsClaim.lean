module

public import QD.Statements.M7.M7bTraceEndsClaim
public import QD.Lib.NormSq
public import QD.Lib.Approx

/-!
# Claim `M7bTraceEndsClaim` ((12.4)): the two-resolvent entries by the ends

proof of Proposition 12.1. Cauchy-Schwarz over the second site and the two orbital indices, and `rank P_x = M`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M7bTraceEndsClaim

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The squared Hilbert-Schmidt norm of `P_x Y` is the sum of the squares of the rows at `x`. -/
lemma hsNorm_proj_mul (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    hsNorm (siteProj M x * Y) = √(∑ a, ∑ j, ‖Y (x, a) j‖ ^ 2) := by
  unfold hsNorm
  congr 1
  have h : ∀ i j, ‖(siteProj M x * Y) i j‖ ^ 2 = if i.1 = x then ‖Y i j‖ ^ 2 else 0 := by
    intro i j
    rw [siteProj, Matrix.diagonal_mul]
    split_ifs <;> simp
  simp only [h]
  rw [Fintype.sum_prod_type, sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The squared Hilbert-Schmidt norm of `Y P_x` is the sum of the squares of the columns at `x`. -/
lemma hsNorm_mul_proj (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    hsNorm (Y * siteProj M x) = √(∑ a, ∑ i, ‖Y i (x, a)‖ ^ 2) := by
  unfold hsNorm
  congr 1
  have h : ∀ i j, ‖(Y * siteProj M x) i j‖ ^ 2 = if j.1 = x then ‖Y i j‖ ^ 2 else 0 := by
    intro i j
    rw [siteProj, Matrix.mul_diagonal]
    split_ifs <;> simp
  simp only [h]
  rw [sum_comm, Fintype.sum_prod_type, sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- `rank P_x = M`: the Hilbert-Schmidt norm of `P_x Y`. -/
lemma hsNorm_proj_mul_le (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    hsNorm (siteProj M x * Y) ≤ √(M : ℝ) * ‖siteProj M x * Y‖ := by
  have h : ∑ a, ∑ j, ‖Y (x, a) j‖ ^ 2 ≤ (M : ℝ) * ‖siteProj M x * Y‖ ^ 2 := by
    have h1 : ∀ a : Fin M, ∑ j, ‖Y (x, a) j‖ ^ 2 ≤ ‖siteProj M x * Y‖ ^ 2 := by
      intro a
      refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) (QD.Lib.Approx.sum_norm_sq_row_le (siteProj M x * Y) (x, a))
      rw [siteProj, Matrix.diagonal_mul]
      simp
    refine (sum_le_sum fun a _ => h1 a).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsNorm_proj_mul]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (norm_nonneg _)]

/-- `rank P_x = M`: the Hilbert-Schmidt norm of `Y P_x`. -/
lemma hsNorm_mul_proj_le (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    hsNorm (Y * siteProj M x) ≤ √(M : ℝ) * ‖Y * siteProj M x‖ := by
  have h : ∑ a, ∑ i, ‖Y i (x, a)‖ ^ 2 ≤ (M : ℝ) * ‖Y * siteProj M x‖ ^ 2 := by
    have h1 : ∀ a : Fin M, ∑ i, ‖Y i (x, a)‖ ^ 2 ≤ ‖Y * siteProj M x‖ ^ 2 := by
      intro a
      refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) (QD.Lib.NormSq.sum_norm_sq_col_le (Y * siteProj M x) (x, a))
      rw [siteProj, Matrix.mul_diagonal]
      simp
    refine (sum_le_sum fun a _ => h1 a).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsNorm_mul_proj]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy-Schwarz in the trace and the sum over the second site. -/
lemma sum_norm_twoRes_le (Y Y' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    ∑ y, ‖twoRes Y Y' x y‖ ≤ (M : ℝ)⁻¹ * hsNorm (siteProj M x * Y) * hsNorm (Y' * siteProj M x) := by
  set f : σ × Fin M × Fin M → ℝ := fun p => ‖Y (x, p.2.1) (p.1, p.2.2)‖ with hf
  set g : σ × Fin M × Fin M → ℝ := fun p => ‖Y' (p.1, p.2.2) (x, p.2.1)‖ with hg
  have h1 : ∑ y, ‖twoRes Y Y' x y‖ ≤ (M : ℝ)⁻¹ * ∑ p, f p * g p := by
    have h2 : ∀ y, ‖twoRes Y Y' x y‖ ≤ (M : ℝ)⁻¹ * ∑ q : Fin M × Fin M, f (y, q) * g (y, q) := by
      intro y
      unfold twoRes
      rw [norm_mul, norm_inv, Complex.norm_natCast, Fintype.sum_prod_type]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg M))
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun b _ => norm_mul _ _)
    refine (sum_le_sum fun y _ => h2 y).trans_eq ?_
    rw [← mul_sum, Fintype.sum_prod_type (f := fun p => f p * g p)]
  have hF : √(∑ p, f p ^ 2) = hsNorm (siteProj M x * Y) := by
    rw [hsNorm_proj_mul, Fintype.sum_prod_type]
    congr 1
    simp only [hf, Fintype.sum_prod_type]
    exact sum_comm
  have hG : √(∑ p, g p ^ 2) = hsNorm (Y' * siteProj M x) := by
    rw [hsNorm_mul_proj, Fintype.sum_prod_type]
    congr 1
    simp only [hg, Fintype.sum_prod_type]
    rw [sum_comm]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg M))
  rw [← hF, ← hG]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ f g

/-- The second inequality of (12.4), from the two rank bounds. -/
lemma inv_mul_le_of_rank {a b p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hap : a ≤ √(M : ℝ) * p) (hbq : b ≤ √(M : ℝ) * q) : (M : ℝ)⁻¹ * a * b ≤ p * q := by
  have hM : (M : ℝ)⁻¹ * M ≤ 1 := inv_mul_le_one
  have h1 := mul_le_mul hap hbq hb (ha.trans hap)
  have h2 : √(M : ℝ) * p * (√(M : ℝ) * q) = M * (p * q) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg M)]
  rw [h2] at h1
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg M))).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg hp hq) hM

/-- **Claim `M7bTraceEndsClaim`** ((12.4)), proof of Proposition 12.1. -/
theorem proof : QD.M7bTraceEndsClaim.Stmt := by
  intro σ _ _ M Y Y'
  refine ⟨fun x => ⟨sum_norm_twoRes_le Y Y' x, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · exact inv_mul_le_of_rank (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _)
      (hsNorm_proj_mul_le Y x) (hsNorm_mul_proj_le Y' x)
  · have h : ∀ x, twoRes Y Y' x y = twoRes Y' Y y x := by
      intro x
      unfold twoRes
      rw [sum_comm]
      exact congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _)
    simp only [h]
    rw [mul_right_comm]
    exact sum_norm_twoRes_le Y' Y y
  · exact inv_mul_le_of_rank (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _)
      (hsNorm_mul_proj_le Y y) (hsNorm_proj_mul_le Y' y)

end QD.M7bTraceEndsClaim
