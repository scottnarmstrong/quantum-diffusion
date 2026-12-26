module

public import QD.Proofs.ContinuationCoefficients.Basic
public import QD.Lib.NormSq

/-!
# Lemma 11.4: the data at one time, and the products `G diag(f) G^*`

(11.15) (proof of Lemma 11.4).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.ContinuationCoefficients

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared Hilbert–Schmidt norm of the block `(x, y)`. -/
noncomputable def blk (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ℝ :=
  ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2

lemma blk_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : 0 ≤ blk G x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blk_conjTranspose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : blk Gᴴ x y = blk G y x := by
  unfold blk
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

lemma hs2_eq_sum_blk (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : hs2 A = ∑ x, ∑ y, blk A x y := by
  unfold hs2 blk
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset Λ))]
  exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]

lemma hs2_orbDiag_mul (f : Λ → ℂ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    hs2 (orbDiag f * A) = ∑ x, ‖f x‖ ^ 2 * ∑ y, blk A x y := by
  rw [hs2_eq_sum_blk]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold blk orbDiag
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, norm_mul, mul_pow]

/-- The bounds at one time which the estimates use. -/
structure Bulk (S : Matrix Λ Λ ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s R h υ : ℝ) : Prop where
  Snonneg : ∀ x y, 0 ≤ S x y
  Ssymm : ∀ x y, S x y = S y x
  Srow : ∀ x, ∑ y, S x y = 1
  Mpos : 1 ≤ M
  MR : (M : ℝ) ≤ R
  R1 : 1 ≤ R
  h1 : 1 ≤ h
  υ0 : 0 < υ
  υ1 : υ ≤ 1
  τ0 : 0 ≤ 1 - s
  τh : (1 - s) * h ^ 2 ≤ 1
  norm : ‖G‖ ≤ R ^ 2 * h ^ 2
  left : ∀ x, ‖siteProj M x * G‖ ≤ R ^ 2 * h
  right : ∀ x, ‖G * siteProj M x‖ ≤ R ^ 2 * h
  row4 : ∀ x, ∑ y, matOpNorm (block G x y) ^ 4 ≤ (M * υ * h) ^ 2
  col4 : ∀ y, ∑ x, matOpNorm (block G x y) ^ 4 ≤ (M * υ * h) ^ 2
  plus : ‖twoRes G Gᴴ‖ ≤ 4 * h ^ 2

namespace Bulk

variable {S : Matrix Λ Λ ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s R h υ : ℝ} (D : Bulk S G s R h υ)

omit D in
lemma blk_le (x y : Λ) : blk G x y ≤ M * matOpNorm (block G x y) ^ 2 :=
  QD.Lib.NormSq.sum_sum_norm_sq_le (block G x y)

omit D in
lemma blk_sq_le (x y : Λ) : blk G x y ^ 2 ≤ (M : ℝ) ^ 2 * matOpNorm (block G x y) ^ 4 := by
  refine (pow_le_pow_left₀ (blk_nonneg _ _ _) (blk_le x y) 2).trans (le_of_eq ?_)
  ring

include D

lemma sum_blk_sq_row (x : Λ) : ∑ y, blk G x y ^ 2 ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
  refine (Finset.sum_le_sum fun y _ => blk_sq_le x y).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (D.row4 x) (sq_nonneg _)).trans (le_of_eq (by ring))

lemma sum_blk_sq_col (y : Λ) : ∑ x, blk G x y ^ 2 ≤ (M : ℝ) ^ 4 * υ ^ 2 * h ^ 2 := by
  refine (Finset.sum_le_sum fun x _ => blk_sq_le x y).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (D.col4 y) (sq_nonneg _)).trans (le_of_eq (by ring))

/-- A column of blocks. -/
lemma sum_blk_col (y : Λ) : ∑ x, blk G x y ≤ M * (R ^ 2 * h) ^ 2 := by
  have e : ∑ x, blk G x y = ∑ b : Fin M, ∑ p : Λ × Fin M, ‖(G * siteProj M y) p (y, b)‖ ^ 2 := by
    have h1 : ∀ (p : Λ × Fin M) (b : Fin M), (G * siteProj M y) p (y, b) = G p (y, b) := fun p b => by
      rw [siteProj, Matrix.mul_diagonal]
      simp
    simp only [h1]
    unfold blk
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M)))]
    rw [Fintype.sum_prod_type]
  rw [e]
  have : ∀ b : Fin M, ∑ p : Λ × Fin M, ‖(G * siteProj M y) p (y, b)‖ ^ 2 ≤ (R ^ 2 * h) ^ 2 := fun b =>
    (QD.Lib.NormSq.sum_norm_sq_col_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (D.right y) 2)
  refine (Finset.sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
  simp

lemma sum_blk_row (x : Λ) : ∑ y, blk G x y ≤ M * (R ^ 2 * h) ^ 2 := by
  have e : ∑ y, blk G x y = ∑ a : Fin M, ∑ p : Λ × Fin M, ‖(Gᴴ * siteProj M x) p (x, a)‖ ^ 2 := by
    have h1 : ∀ (p : Λ × Fin M) (a : Fin M), (Gᴴ * siteProj M x) p (x, a) = conj (G (x, a) p) := fun p a => by
      rw [siteProj, Matrix.mul_diagonal]
      simp
    simp only [h1, RCLike.norm_conj]
    unfold blk
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
  have hn : ‖Gᴴ * siteProj M x‖ ≤ R ^ 2 * h := by
    have hP : (siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)ᴴ = siteProj M x := by
      unfold siteProj
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext p
      simp [apply_ite (star : ℂ → ℂ)]
    have e2 : Gᴴ * siteProj M x = (siteProj M x * G)ᴴ := by rw [Matrix.conjTranspose_mul, hP]
    rw [e2, Matrix.l2_opNorm_conjTranspose]
    exact D.left x
  rw [e]
  have : ∀ a : Fin M, ∑ p : Λ × Fin M, ‖(Gᴴ * siteProj M x) p (x, a)‖ ^ 2 ≤ (R ^ 2 * h) ^ 2 := fun a =>
    (QD.Lib.NormSq.sum_norm_sq_col_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  refine (Finset.sum_le_sum fun a _ => this a).trans (le_of_eq ?_)
  simp

end Bulk

/-- The first bound of (11.15). -/
lemma hs2_product_le {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ} {B C : ℝ} (hB : ‖G‖ ≤ B)
    (hC : ∀ x, ∑ y, blk G y x ≤ C) : hs2 (G * orbDiag f * Gᴴ) ≤ B ^ 2 * (C * ∑ x, ‖f x‖ ^ 2) := by
  rw [Matrix.mul_assoc]
  refine (hs2_mul_le _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hB 2) ?_ (hs2_nonneg _) (sq_nonneg _))
  rw [hs2_orbDiag_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [blk_conjTranspose]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (sq_nonneg _)

/-- The second bound of (11.15). -/
lemma blk_product_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f : Λ → ℂ) (x y : Λ) :
    blk (G * orbDiag f * Gᴴ) x y ≤ (∑ z, ‖f z‖ * blk G x z) * ∑ z, ‖f z‖ * blk G y z := by
  set α : Λ → Fin M → ℝ := fun u a => ∑ p : Λ × Fin M, ‖f p.1‖ * ‖G (u, a) p‖ ^ 2 with hα
  have hsum : ∀ u, ∑ a, α u a = ∑ z, ‖f z‖ * blk G u z := by
    intro u
    simp only [hα, blk, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
  set Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := G * orbDiag f * Gᴴ with hY
  have hentry : ∀ a b, ‖Y (x, a) (y, b)‖ ^ 2 ≤ α x a * α y b := by
    intro a b
    have h1 : ‖Y (x, a) (y, b)‖ ≤
        ∑ p : Λ × Fin M, (√‖f p.1‖ * ‖G (x, a) p‖) * (√‖f p.1‖ * ‖G (y, b) p‖) := by
      rw [hY, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => le_of_eq ?_)
      rw [orbDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, norm_mul, norm_mul, norm_star]
      have := Real.mul_self_sqrt (norm_nonneg (f p.1))
      linear_combination (-(‖G (x, a) p‖ * ‖G (y, b) p‖)) * this
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Λ × Fin M))
      (fun p => √‖f p.1‖ * ‖G (x, a) p‖) (fun p => √‖f p.1‖ * ‖G (y, b) p‖)
    simp only [mul_pow (√_), Real.sq_sqrt (norm_nonneg _)] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [← hsum, ← hsum, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b

end QD.ContinuationCoefficients
