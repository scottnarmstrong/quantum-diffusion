module

public import QD.Statements.M2.M2Inverses
public import QD.Statements.Exist.ExistNNRange
public import QD.Lib.Walk
public import QD.Lib.BlockNorm
public import QD.Lib.BlockSchur
public import QD.Lib.PolyInverse
public import QD.Lib.SiteBounds
public import Mathlib.Analysis.Complex.Exponential

/-!
# Proof of Lemma 6.14: two estimates for inverses
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QD.Lib.BlockSchur QD.Lib.SiteBounds

namespace QD.M2Inverses

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma supDist_symm (x y : Fin 3 → ℤ) : supDist x y = supDist y x :=
  Finset.sup_congr rfl fun i _ => by omega

lemma exponential_bound (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ) (hZ : IsUnit Z)
    (hr : OrbHasRange 1 Z) (hb₁ : 0 ≤ b₁) (hoff : ∀ x y : Λ, x ≠ y → ‖block Z x y‖ ≤ b₁)
    (hinv : ‖Z⁻¹‖ ≤ b₂) (x y : Λ) :
    ‖block Z⁻¹ x y‖ ≤ 2 * b₂ * Real.exp (-(1 / 108 * supDist x.1 y.1) / (1 + b₁ * b₂)) := by
  have hb₂ : 0 ≤ b₂ := (norm_nonneg _).trans hinv
  have hbb : 0 ≤ b₁ * b₂ := mul_nonneg hb₁ hb₂
  set l : ℝ := 1 / 108 / (1 + b₁ * b₂) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    linarith
  have hlb : l * (b₁ * b₂) ≤ 1 / 108 := by
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set d : Λ × Fin M → ℝ := fun p => supDist p.1.1 y.1 with hd
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => (Real.exp (l * d p) : ℂ) with hD
  set D' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := Matrix.diagonal fun p => (Real.exp (-(l * d p)) : ℂ) with hD'
  have hDD : D * D' = 1 := by
    rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hDD' : D' * D = 1 := mul_eq_one_comm.mp hDD
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  set Z' := D * Z * D' with hZ'
  set W := D * Z⁻¹ * D' with hW
  have hZW : Z' * W = 1 := by
    calc Z' * W = D * Z * (D' * D) * Z⁻¹ * D' := by simp only [hZ', hW, Matrix.mul_assoc]
      _ = D * (Z * Z⁻¹) * D' := by rw [hDD', Matrix.mul_one, Matrix.mul_assoc D Z]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Z hdet, Matrix.mul_one, hDD]
  have happ : ∀ (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) p q,
      (D * A * D') p q = (Real.exp (l * d p - l * d q) : ℂ) * A p q := fun A p q => by
    rw [hD, hD', Matrix.mul_diagonal, Matrix.diagonal_mul, sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul]
    ring
  set E := Z' - Z with hE
  have hEn : ‖E‖ ≤ 27 * (2 * l * b₁) := by
    let K : Λ → Λ → ℝ := fun u v => if supDist u.1 v.1 ≤ 1 then 2 * l * b₁ else 0
    have hK0 : (0 : ℝ) ≤ 2 * l * b₁ := by positivity
    refine norm_le_of_block_le E K _ (by positivity) (fun u v => ?_) (fun u v => ?_) (fun u => ?_) fun u v => ?_
    · simp only [K]
      split_ifs
      exacts [hK0, le_rfl]
    · simp only [K, supDist_symm u.1]
    · simp only [K]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_supDist_le_one u) hK0
    · set t : ℝ := l * supDist u.1 y.1 - l * supDist v.1 y.1 with ht
      have hblock : block E u v = (((Real.exp t - 1 : ℝ)) : ℂ) • block Z u v := by
        ext a b
        change Z' (u, a) (v, b) - Z (u, a) (v, b) = _
        rw [hZ', happ]
        simp only [Matrix.smul_apply, block, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, hd, ht]
        ring
      rw [hblock, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      simp only [K]
      split_ifs with h
      · by_cases huv : u = v
        · have : t = 0 := by rw [ht, huv, sub_self]
          rw [this, Real.exp_zero, sub_self, abs_zero, zero_mul]
          exact hK0
        · have htl : |t| ≤ l := by
            have h1 := QD.Lib.Walk.supDist_triangle u.1 v.1 y.1
            have h2 := QD.Lib.Walk.supDist_triangle v.1 u.1 y.1
            rw [supDist_symm v.1 u.1] at h2
            have h3 : (supDist u.1 y.1 : ℝ) ≤ 1 + supDist v.1 y.1 := by exact_mod_cast (by omega :
              supDist u.1 y.1 ≤ 1 + supDist v.1 y.1)
            have h4 : (supDist v.1 y.1 : ℝ) ≤ 1 + supDist u.1 y.1 := by exact_mod_cast (by omega :
              supDist v.1 y.1 ≤ 1 + supDist u.1 y.1)
            rw [ht, ← mul_sub, abs_mul, abs_of_nonneg hl0]
            exact mul_le_of_le_one_right hl0 (abs_le.mpr ⟨by linarith, by linarith⟩)
          have he : |Real.exp t - 1| ≤ 2 * l :=
            (Real.abs_exp_sub_one_le (htl.trans hl1)).trans (by linarith)
          exact mul_le_mul he (hoff u v huv) (norm_nonneg _) (by positivity)
      · have h0 : block Z u v = 0 := hr u v (by exact_mod_cast not_le.mp h)
        rw [h0, norm_zero, mul_zero]
  have hres : W = Z⁻¹ - Z⁻¹ * E * W := by
    have h1 : Z⁻¹ * E * W = Z⁻¹ - W := by
      rw [hE, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Z⁻¹ Z', hZW, Matrix.mul_one,
        Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul]
    rw [h1, sub_sub_cancel]
  have hsmall : ‖Z⁻¹ * E‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hinv hEn (norm_nonneg _) hb₂).trans ?_)
    linarith
  have hWn : ‖W‖ ≤ 2 * b₂ := by
    have h1 : ‖W‖ ≤ ‖Z⁻¹‖ + ‖Z⁻¹ * E * W‖ := by
      conv_lhs => rw [hres]
      exact norm_sub_le _ _
    have h2 : ‖Z⁻¹ * E * W‖ ≤ 1 / 2 * ‖W‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    linarith
  have hblock : block W x y = (Real.exp (l * supDist x.1 y.1) : ℂ) • block Z⁻¹ x y := by
    ext a b
    change W (x, a) (y, b) = _
    rw [hW, happ]
    simp [block, hd, QD.Lib.Walk.supDist_self]
  have h := (QD.Lib.norm_block_le W x y).trans hWn
  rw [hblock, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hexp : -(1 / 108 * (supDist x.1 y.1 : ℝ)) / (1 + b₁ * b₂) = -(l * supDist x.1 y.1) := by
    rw [hl]
    ring
  rw [hexp, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

theorem proof : QD.ExistNNRange.Stmt → QD.M2Inverses.Stmt := by
  intro _
  refine ⟨⟨1 / 108, by norm_num, ?_⟩, QD.Lib.PolyInverse.exists_polyInverse_approx⟩
  · intro Λ M Z b₁ b₂ hZ hr hb₁ hoff hinv x y
    exact exponential_bound Z b₁ b₂ hZ hr hb₁ hoff hinv x y

end QD.M2Inverses
