module

public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Lattice
public import QD.Defs.M3.Columns
public import QD.Lib.OrbitalNorms
public import QD.Lib.MatrixNorms

/-!
# Library: elementary facts on sites and columns
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.M3

namespace QD.Lib.SiteFacts

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma card_of_isCubeOfSide {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (h : IsCubeOfSide Λ n) : Fintype.card Λ = n ^ 3 := by
  obtain ⟨a, rfl⟩ := h
  rw [Fintype.card_coe]
  unfold cube box
  rw [Pi.card_Icc]
  have e : ∀ i : Fin 3, (Finset.Icc (a i + 1) (a i + n)).card = n := by
    intro i
    rw [Int.card_Icc]
    have : a i + (n : ℤ) + 1 - (a i + 1) = n := by ring
    rw [this, Int.toNat_natCast]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma im_siteTrace_bounds (hM : 1 ≤ M) {R : ℝ} (B : Matrix (Fin M) (Fin M) ℂ)
    (h1 : (matImPart B - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (h2 : (((R : ℝ) : ℂ) • 1 - matImPart B).PosSemidef) :
    R⁻¹ ≤ ((M : ℂ)⁻¹ * ∑ a, B a a).im ∧ ((M : ℂ)⁻¹ * ∑ a, B a a).im ≤ R := by
  have hd : ∀ a, R⁻¹ ≤ (B a a).im ∧ (B a a).im ≤ R := by
    intro a
    have e1 := h1.diag_nonneg (i := a)
    have e2 := h2.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, QD.Lib.matImPart_diag, smul_eq_mul, mul_one] at e1 e2
    rw [← Complex.ofReal_sub, Complex.zero_le_real] at e1 e2
    constructor <;> linarith
  have e : ((M : ℂ)⁻¹ * ∑ a, B a a).im = (M : ℝ)⁻¹ * ∑ a, (B a a).im := by
    rw [show (M : ℂ)⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [e]
  have hs1 : (M : ℝ) * R⁻¹ ≤ ∑ a, (B a a).im := by
    calc (M : ℝ) * R⁻¹ = ∑ _a : Fin M, R⁻¹ := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => (hd a).1
  have hs2 : ∑ a, (B a a).im ≤ (M : ℝ) * R := by
    calc ∑ a, (B a a).im ≤ ∑ _a : Fin M, R := Finset.sum_le_sum fun a _ => (hd a).2
      _ = _ := by simp
  constructor
  · rw [le_inv_mul_iff₀ hM']
    exact hs1
  · rw [inv_mul_le_iff₀ hM']
    exact hs2

lemma im_g_bounds (hM : 1 ≤ M) {R : ℝ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Λ → ℂ}
    (hg : ∀ x, g₀ x = siteTrace G₀ x)
    (hb : ∀ x, (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef) (x : Λ) :
    R⁻¹ ≤ (g₀ x).im ∧ (g₀ x).im ≤ R := by
  rw [hg x]
  exact im_siteTrace_bounds hM (block G₀ x x) (hb x).1 (hb x).2

/-- The column weight is bounded by the square of the block norm. -/
lemma columnWeight_le (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ x : Λ) (ψ : Fin M → ℂ) (hψ : IsUnitVec ψ) :
    columnWeight Z x₀ ψ x ≤ ‖block Z x x₀‖ ^ 2 := by
  have h := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (block Z x x₀) ψ
  have h1 : ∑ j, ‖ψ j‖ ^ 2 = 1 := hψ
  rw [h1, mul_one] at h
  exact h

end QD.Lib.SiteFacts
