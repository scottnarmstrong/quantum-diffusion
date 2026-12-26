module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Lib.EnergyForm
public import Mathlib.Analysis.Matrix.Order

/-!
# Library: the average of a grid, and two bounds for relative norms

The averaging matrix `QD.cellAverage` of a partition: its real form, its sign, its row sums and its symmetry
(§5.5). The lower bound `a / (a + τ)` of the energy form, and the relative norm of a bounded diagonal
matrix for a form with a lower bound.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ)

/-- The averaging matrix of a partition, with real entries. -/
noncomputable def realAverage : Matrix Λ Λ ℝ :=
  fun x y => if 𝒢.part x.1 = 𝒢.part y.1 then ((𝒢.part x.1).card : ℝ)⁻¹ else 0

/-- `𝒬` is the complex form of the real averaging matrix. -/
lemma cellAverage_eq_cplx : cellAverage 𝒢 = cplx (realAverage 𝒢) := by
  ext x y
  simp only [cellAverage, cplx, realAverage, Matrix.map_apply, apply_ite Complex.ofReal, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_zero]

/-- The entries of the average are nonnegative. -/
lemma realAverage_nonneg (x y : Λ) : 0 ≤ realAverage 𝒢 x y := by
  unfold realAverage
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- The cell of a site is nonempty. -/
lemma card_part_pos (x : Λ) : (0 : ℝ) < (𝒢.part x.1).card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.1, 𝒢.mem_part x.2⟩)

/-- The rows of the average sum to one. -/
lemma realAverage_row_sum (x : Λ) : ∑ y, realAverage 𝒢 x y = 1 := by
  have hcell : Λ.filter (fun y => 𝒢.part x.1 = 𝒢.part y) = 𝒢.part x.1 := by
    ext y
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      rw [h]
      exact 𝒢.mem_part hy
    · intro hy
      have hyΛ : y ∈ Λ := 𝒢.part_subset _ hy
      exact ⟨hyΛ, (𝒢.part_eq_of_mem (𝒢.part_mem.mpr x.2) hy).symm⟩
  unfold realAverage
  rw [Finset.sum_coe_sort Λ (fun y => if 𝒢.part x.1 = 𝒢.part y then ((𝒢.part x.1).card : ℝ)⁻¹ else 0),
    ← Finset.sum_filter, hcell, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (card_part_pos 𝒢 x).ne']

/-- `𝒬𝟙 = 𝟙`. -/
lemma cellAverage_mulVec_one : cellAverage 𝒢 *ᵥ 1 = 1 := by
  funext x
  have h := congrArg (fun t : ℝ => (t : ℂ)) (realAverage_row_sum 𝒢 x)
  simpa [cellAverage_eq_cplx, Matrix.mulVec, dotProduct, cplx] using h

/-- `𝒬ᵗ = 𝒬`. -/
lemma cellAverage_transpose : (cellAverage 𝒢)ᵀ = cellAverage 𝒢 := by
  ext x y
  by_cases h : 𝒢.part x.1 = 𝒢.part y.1
  · simp [cellAverage, h]
  · simp [cellAverage, h, Ne.symm h]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The energy form lies above `a/(a + τ)`. -/
lemma energyForm_lower {S : Matrix n n ℝ} (hL : (1 - cplx S).PosSemidef) {τ a : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
    (f : n → ℂ) : a / (a + τ) * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (energyForm S τ a *ᵥ f)).re := by
  have hb : 0 < a + τ := by linarith
  have hsa : IsSelfAdjoint (1 - cplx S) := hL.isHermitian
  have hle : algebraMap ℝ (Matrix n n ℂ) (a / (a + τ)) ≤ energyForm S τ a := by
    rw [energyForm, (QD.Lib.EnergyForm.isUnit_add_and_eq_cfc hL a hb).2]
    refine algebraMap_le_cfc _ _ _ (fun x hx => ?_)
      ((Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn _) hsa
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
    rw [div_le_div_iff₀ hb (by linarith)]
    nlinarith [mul_nonneg hx0 hτ]
  have h := (Matrix.le_iff.1 hle).re_dotProduct_nonneg f
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, RCLike.smul_re] at h
  have e : RCLike.re (star f ⬝ᵥ f) = ∑ x, ‖f x‖ ^ 2 := by
    simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rwa [e] at h

/-- A diagonal matrix bounded by `M` has relative norm at most `M/r` for a form above `r`. -/
lemma relNorm_diagonal_le {Φ : Matrix n n ℂ} {d : n → ℂ} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hd : ∀ x, ‖d x‖ ≤ M) (hΦ : ∀ f : n → ℂ, r * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) :
    relNorm Φ (Matrix.diagonal d) ≤ ENNReal.ofReal (M / r) := by
  refine sInf_le fun f w => ?_
  have hsq : ∀ g : n → ℂ, √(∑ x, ‖g x‖ ^ 2) ≤ √((star g ⬝ᵥ (Φ *ᵥ g)).re) / √r := by
    intro g
    rw [le_div_iff₀ (Real.sqrt_pos.2 hr), mul_comm, ← Real.sqrt_mul hr.le]
    exact Real.sqrt_le_sqrt (hΦ g)
  have h : ‖star f ⬝ᵥ (Matrix.diagonal d *ᵥ w)‖ ≤
      M / r * √((star f ⬝ᵥ (Φ *ᵥ f)).re) * √((star w ⬝ᵥ (Φ *ᵥ w)).re) := by
    calc ‖star f ⬝ᵥ (Matrix.diagonal d *ᵥ w)‖
        ≤ ∑ x, M * (‖f x‖ * ‖w x‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [Matrix.mulVec_diagonal, Pi.star_apply, norm_mul, norm_mul, norm_star, mul_left_comm]
          exact mul_le_mul_of_nonneg_right (hd x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M * ∑ x, ‖f x‖ * ‖w x‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (√((star f ⬝ᵥ (Φ *ᵥ f)).re) / √r * (√((star w ⬝ᵥ (Φ *ᵥ w)).re) / √r)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          exact (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
            (mul_le_mul (hsq f) (hsq w) (Real.sqrt_nonneg _) (by positivity))
      _ = _ := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hr.le]
          ring
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (div_nonneg hM hr.le), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end QD.Lib
