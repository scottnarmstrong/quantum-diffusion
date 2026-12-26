module

public import QD.Proofs.M12Averages.Matrix
public import QD.Proofs.M12Averages.Data
public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Transforms
public import QD.Defs.M11.Cube
public import QD.Lib.SlidingAverage
public import QD.Lib.PairBounds
public import QD.Lib.GridDiameter
public import QD.Lib.GridTerm
public import QD.Lib.Eigenbasis
public import QD.Lib.GridBoxCells
public import QD.Lib.RefInverse
public import QD.Lib.Schur
public import QD.Lib.BranchRegularity.Limit

/-!
# Lemma 17.3: the four transforms

The transform `T'` of the pair on the sliding average, the grid transforms `T̂` (at the pair) and `T₀` (real), and `T`
(proof of Lemma 17.3).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open QD.Lib.SlidingAverage

namespace QD.M12Averages

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The constant of the weight differences. -/
@[expose] noncomputable def weightConst (κ : ℝ) : ℝ := 1 / κ + 1 / κ ^ 3 + 4 / κ ^ 2

/-- Cauchy–Schwarz for a sum with nonnegative weights. -/
lemma norm_sum_weight_le {ι : Type*} [Fintype ι] (b : ι → ℝ) (u : ι → ℂ) (hb : ∀ y, 0 ≤ b y) {s t r : ℝ}
    (hs : ∑ y, b y ≤ s) (ht : ∑ y, ‖u y‖ ^ 2 * b y ≤ t) (hr : 0 ≤ r) (h : s * t ≤ r ^ 2) :
    ‖∑ y, u y * (b y : ℂ)‖ ≤ r := by
  have h1 : ‖∑ y, u y * (b y : ℂ)‖ ≤ ∑ y, b y * ‖u y‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb y), mul_comm]
  have h2 : (∑ y, b y * ‖u y‖) ^ 2 ≤ (∑ y, b y) * ∑ y, ‖u y‖ ^ 2 * b y := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hb y)
      (fun y _ => mul_nonneg (sq_nonneg _) (hb y)) fun y _ => le_of_eq ?_
    ring
  have ht0 : 0 ≤ ∑ y, ‖u y‖ ^ 2 * b y := Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hb y)
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun y _ => hb y).trans hs
  exact h1.trans (le_of_sq_le_sq (h2.trans ((mul_le_mul hs ht ht0 hs0).trans h)) hr)

/-- The column sums of `1 + diag(w) R`. -/
lemma transpose_sum_apply (w : Λ → ℂ) (R : Matrix Λ Λ ℂ) (x : Λ) :
    ((1 + Matrix.diagonal w * R)ᵀ *ᵥ fun _ => (1 : ℂ)) x = 1 + ∑ y, w y * R y x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul, mul_one,
    Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The row sums of a transform on an average with row sums one. -/
lemma transformT_mulVec_one {R : Matrix Λ Λ ℂ} (hR : (R *ᵥ fun _ => (1 : ℂ)) = fun _ => 1) (τ : ℝ) (Δ c : ℂ)
    (v : Λ → ℂ) : (transformT R τ Δ c v *ᵥ fun _ => (1 : ℂ)) = fun x => 1 + τ / (Δ + τ * c) * (v x - c) := by
  funext x
  rw [transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hR, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_diagonal, mul_one, smul_eq_mul]

lemma slidingTransform_mulVec_one {R : Matrix Λ Λ ℂ} (hR : (R *ᵥ fun _ => (1 : ℂ)) = fun _ => 1) (υ : Λ → ℝ) :
    (slidingTransform R υ *ᵥ fun _ => (1 : ℂ)) = fun x => (υ x : ℂ) := by
  funext x
  rw [slidingTransform, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hR, Pi.add_apply,
    Matrix.mulVec_diagonal, mul_one, add_sub_cancel]

/-- A transform minus the real transform is `diag(w) R` with the difference of the weights. -/
lemma transformT_eq (R : Matrix Λ Λ ℂ) (τ : ℝ) (Δ c : ℂ) (v : Λ → ℂ) (υ : Λ → ℝ) :
    transformT R τ Δ c v = 1 + Matrix.diagonal
      (fun x => ((υ x : ℂ) - 1) + (τ / (Δ + τ * c) * (v x - c) - ((υ x : ℂ) - 1))) * R := by
  ext x y
  rw [transformT, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    add_sub_cancel, smul_eq_mul, mul_assoc]

lemma transformT_sub (R : Matrix Λ Λ ℂ) (τ : ℝ) (Δ c : ℂ) (v : Λ → ℂ) (υ : Λ → ℝ) :
    transformT R τ Δ c v - slidingTransform R υ =
      Matrix.diagonal (fun x => τ / (Δ + τ * c) * (v x - c) - ((υ x : ℂ) - 1)) * R := by
  rw [transformT_eq R τ Δ c v υ, slidingTransform, add_sub_add_left_eq_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]
  simp only [add_sub_cancel_left]

/-- A matrix near the identity has an inverse of norm at most `2`. -/
lemma isUnit_norm_inv_of_near_one [Nonempty Λ] {A : Matrix Λ Λ ℂ} (h : ‖A - 1‖ ≤ 1 / 2) : IsUnit A ∧ ‖A⁻¹‖ ≤ 2 := by
  have h' := QD.Lib.RefInverse.isUnit_and_norm_inv_le_of_near (A := A) (B := 1) (Bi := 1) (b := 1) (e := 1 / 2)
    (one_mul 1) norm_one.le (by rw [norm_sub_rev]; exact h) (by norm_num)
  rwa [mul_one] at h'

/-- The difference of `T̂⁻¹T'` and `T₀⁻¹T`. -/
lemma norm_quotient_sub_le {That T₀ T T' : Matrix Λ Λ ℂ} (hU : IsUnit That) (hU0 : IsUnit T₀) {a b c d e : ℝ}
    (hh : ‖That⁻¹‖ ≤ a) (h0 : ‖T₀⁻¹‖ ≤ b) (hT : ‖T‖ ≤ c) (hd : ‖T' - T‖ ≤ d) (he : ‖T₀ - That‖ ≤ e) :
    ‖That⁻¹ * T' - T₀⁻¹ * T‖ ≤ a * d + a * e * b * c := by
  have hdet := (Matrix.isUnit_iff_isUnit_det That).1 hU
  have hdet0 := (Matrix.isUnit_iff_isUnit_det T₀).1 hU0
  have ha : 0 ≤ a := (norm_nonneg _).trans hh
  have hb : 0 ≤ b := (norm_nonneg _).trans h0
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have e1 : That⁻¹ * (T₀ - That) * T₀⁻¹ = That⁻¹ - T₀⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet0, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have e2 : That⁻¹ * T' - T₀⁻¹ * T = That⁻¹ * (T' - T) + That⁻¹ * (T₀ - That) * T₀⁻¹ * T := by
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel]
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hh hd (norm_nonneg _) ha)) ?_)
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hh he (norm_nonneg _) ha)) h0 (norm_nonneg _) (mul_nonneg ha he0))) hT (norm_nonneg _)
    (mul_nonneg (mul_nonneg ha he0) hb))

/-- The column sums of the cell average against a function with small cell mean squares. -/
lemma sum_cell_col (𝒢 : Finpartition Λ) (u : Λ → ℂ) (x : Λ) :
    ∑ y, ‖u y‖ ^ 2 * QD.Lib.realAverage 𝒢 y x = boxMean (𝒢.part x.1) (fun y => ‖u y‖ ^ 2) := by
  rw [boxMean, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : 𝒢.part y.1 = 𝒢.part x.1 ↔ y.1 ∈ 𝒢.part x.1 := (𝒢.mem_part_iff_part_eq_part y.2 x.2).symm
  unfold QD.Lib.realAverage
  by_cases hy : y.1 ∈ 𝒢.part x.1
  · rw [ite_eq_left (h.2 hy), ite_eq_left hy, h.2 hy, div_eq_mul_inv]
  · rw [ite_eq_right (mt h.1 hy), ite_eq_right hy, mul_zero, zero_div]

lemma sum_cell_col_one (𝒢 : Finpartition Λ) (x : Λ) : ∑ y, QD.Lib.realAverage 𝒢 y x = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (QD.Lib.realAverage_row_sum 𝒢 x)
  unfold QD.Lib.realAverage
  by_cases h : 𝒢.part y.1 = 𝒢.part x.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma cellAverage_apply_eq (𝒢 : Finpartition Λ) (x y : Λ) : cellAverage 𝒢 x y = (QD.Lib.realAverage 𝒢 x y : ℂ) := by
  rw [QD.Lib.cellAverage_eq_cplx]
  rfl

/-- The inverse of a matrix which is block diagonal along the cells of a grid of level `ℓ` has range `3ℓ`. -/
lemma siteHasRange_inv_of_cells {ℓ : ℕ} {𝒢 : Finpartition Λ} (hg : IsGridOfLevel ℓ Λ 𝒢) {A : Matrix Λ Λ ℂ}
    (hu : IsUnit A) (hA : ∀ x y : Λ, 𝒢.part x.1 ≠ 𝒢.part y.1 → A x y = 0) : SiteHasRange (3 * (ℓ : ℝ)) A⁻¹ := by
  intro x y h
  refine inv_apply_eq_zero_of_fiber (fun z : Λ => 𝒢.part z.1) hu hA fun hp => ?_
  have h0 := (cellAverage_facts hg).2.1 x y h
  unfold cellAverage at h0
  rw [ite_eq_left hp, inv_eq_zero, Nat.cast_eq_zero] at h0
  exact Finset.card_ne_zero_of_mem (𝒢.mem_part x.2) h0

lemma cells_eq_zero {𝒢 : Finpartition Λ} (w : Λ → ℂ) {x y : Λ} (h : 𝒢.part x.1 ≠ 𝒢.part y.1) :
    (1 + Matrix.diagonal w * cellAverage 𝒢) x y = 0 := by
  have hxy : x ≠ y := fun e => h (by rw [e])
  rw [Matrix.add_apply, Matrix.one_apply_ne hxy, Matrix.diagonal_mul, cellAverage, ite_eq_right h, mul_zero, add_zero]

variable {c : Fin 3 → ℤ} {n ℓ : ℕ}

lemma siteHasRange_slidingAverage : SiteHasRange (ℓ : ℝ) (slidingAverage Λ ℓ) := by
  intro x y h
  rw [slidingAverage_apply, Complex.ofReal_eq_zero]
  by_contra h0
  exact absurd h (not_lt.2 (by exact_mod_cast supDist_le_of_avgReal_ne_zero h0))

lemma norm_slidingAverage_le (hℓn : ℓ + 1 ≤ n) : ‖slidingAverage (cube c n) ℓ‖ ≤ 8 := by
  have e : ∀ x y : cube c n, ‖slidingAverage (cube c n) ℓ x y‖ = avgReal (cube c n) ℓ x y := fun x y => by
    rw [slidingAverage_apply, Complex.norm_real, Real.norm_of_nonneg (avgReal_nonneg x y)]
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ (by norm_num) (fun x => ?_) fun y => ?_
  · simp only [e]
    rw [avgReal_row_sum]
    norm_num
  · simp only [e]
    exact sum_avgReal_col_le_eight hℓn y

/-- The sliding transform is near the identity: Jensen in each column. -/
lemma norm_sliding_diagonal_le (hℓn : ℓ + 1 ≤ n) (w : cube c n → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ y : cube c n, boxMean (nbhd (cube c n) ℓ y.1) (fun x => ‖w x‖ ^ 2) ≤ d ^ 2) :
    ‖Matrix.diagonal w * slidingAverage (cube c n) ℓ‖ ≤ 3 * d := by
  refine norm_diagonal_mul_le _ (avgReal (cube c n) ℓ) (fun x y => slidingAverage_apply x y) avgReal_nonneg
    avgReal_row_sum w (mul_nonneg (by norm_num) hd) fun y => ?_
  refine (sum_avgReal_col_le hℓn y _ (fun x => sq_nonneg _) (h y)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end QD.M12Averages
