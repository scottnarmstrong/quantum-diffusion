module

public import QD.Proofs.IncrementsCharacter.Cutoffs

/-!
# Lemma 20.5: the column norms of the dyadic pieces (20.11)

proof of Lemma 20.5: the column of the `j`-th piece at the origin is bounded by `2 |q| 2^j / r` times the column
of `T`, and for `j ≥ 3` by the same factor times the tail of `T` outside the ball of radius `4 · 2^{j-3}`. Also the
measurability of the column norms.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace QD.IncrementsCharacter

open QD.Lib.ColumnParseval QD.Lib.MatrixCalculus

variable {M : ℕ}

/-- The normalized squared norm of the column of blocks at the origin. -/
noncomputable def colv (X : Hil M →L[ℂ] Hil M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ o : Fin M, ‖X (basisVec 0 o)‖ ^ 2

lemma tsum_col (X : Hil M →L[ℂ] Hil M) (y : Site) :
    ∑' x : Site, hsNorm (siteBlock M X x y) ^ 2 = ∑ o : Fin M, ‖X (basisVec y o)‖ ^ 2 :=
  (hasSum_column X y).tsum_eq

lemma colv_eq (X : Hil M →L[ℂ] Hil M) :
    (M : ℝ)⁻¹ * ∑' x : Site, hsNorm (siteBlock M X x 0) ^ 2 = colv X := by
  rw [tsum_col]
  rfl

lemma colv_nonneg (X : Hil M →L[ℂ] Hil M) : 0 ≤ colv X :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_basisVec_eq (x : Site) (o : Fin M) : ‖(basisVec x o : Hil M)‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num), norm_one]

lemma colv_le_sq (X : Hil M →L[ℂ] Hil M) {b : ℝ} (h : ‖X‖ ≤ b) : colv X ≤ b ^ 2 := by
  have h1 : ∀ o : Fin M, ‖X (basisVec 0 o)‖ ^ 2 ≤ b ^ 2 := fun o => by
    refine pow_le_pow_left₀ (norm_nonneg _) ((X.le_opNorm _).trans ?_) 2
    rw [norm_basisVec_eq, mul_one]
    exact h
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => h1 o)
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))

/-- A columnwise bound `‖X e‖ ≤ b ‖Y e‖` gives `colv X ≤ b² colv Y`. -/
lemma colv_mono {X Y : Hil M →L[ℂ] Hil M} {b : ℝ} (h : ∀ v, ‖X v‖ ≤ b * ‖Y v‖) : colv X ≤ b ^ 2 * colv Y := by
  have h1 : ∀ o : Fin M, ‖X (basisVec 0 o)‖ ^ 2 ≤ b ^ 2 * ‖Y (basisVec 0 o)‖ ^ 2 := fun o => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2
  unfold colv
  rw [mul_left_comm (b ^ 2), Finset.mul_sum _ _ (b ^ 2)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => h1 o) (inv_nonneg.2 (Nat.cast_nonneg _))

/-! ### The blocks of a dyadic piece -/

lemma ph_zero (q : R3) (r : ℝ) : ph q r 0 = 1 := by
  have h : Site.toE (0 : Site) = 0 := by
    ext i
    simp [Site.toE]
  rw [ph, h, smul_zero, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma toE_zero' : Site.toE (0 : Site) = 0 := by
  ext i
  simp [Site.toE]

lemma norm_ph_sub_one_le (q : R3) {r : ℝ} (hr : 0 < r) (x : Site) : ‖ph q r x - 1‖ ≤ ‖q‖ * Site.norm x / r := by
  rw [ph]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), Site.norm]
  ring

variable {q : R3} {r : ℝ} {j : ℕ} {B T : Hil M →L[ℂ] Hil M}

/-- The squared Hilbert-Schmidt norm of a block of a piece at the origin. -/
lemma hsNorm_piece (hB : ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ) (x : Site) :
    hsNorm (siteBlock M B x 0) ^ 2 =
      ‖(ph q r x - 1) * wt j (Site.toE x)‖ ^ 2 * hsNorm (siteBlock M T x 0) ^ 2 := by
  rw [hsNorm_siteBlock_sq, hsNorm_siteBlock_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o' _ => ?_
  have h := hB (x, o) (0, o')
  dsimp only at h
  rw [h, ph_zero, toE_zero', sub_zero, norm_mul, mul_pow]

lemma norm_coef_le (q : R3) {r : ℝ} (hr : 0 < r) (j : ℕ) (x : Site) :
    ‖(ph q r x - 1) * wt j (Site.toE x)‖ ≤ 2 * ‖q‖ * 2 ^ j / r := by
  by_cases h : wt j (Site.toE x) = 0
  · rw [h, mul_zero, norm_zero]
    positivity
  have h1 : Site.norm x ≤ 2 ^ (j + 1) := (norm_lt_of_wt_ne h).le
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_mshape_le _ _)).trans
    ((norm_ph_sub_one_le q hr x).trans ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg q)) hr.le).trans_eq ?_
  rw [pow_succ]
  ring

/-- **The column of a piece** is bounded by that of `T` (proof of Lemma 20.5). -/
lemma colv_piece_le (hr : 0 < r) (hB : ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ) : colv B ≤ (2 * ‖q‖ * 2 ^ j / r) ^ 2 * colv T := by
  rw [← colv_eq, ← colv_eq, mul_left_comm, ← tsum_mul_left (a := (2 * ‖q‖ * 2 ^ j / r) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  refine Summable.tsum_le_tsum (fun x => ?_) (hasSum_column B 0).summable
    ((hasSum_column T 0).summable.mul_left _)
  rw [hsNorm_piece hB]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_coef_le q hr j x) 2) (sq_nonneg _)

/-- The tail of the column of `T` outside the ball of radius `4R`. -/
noncomputable def tailcol (R : ℝ) (T : Hil M →L[ℂ] Hil M) : ℝ :=
  (M : ℝ)⁻¹ * ∑' x : Site, if 4 * R < Site.norm (x - 0) then hsNorm (siteBlock M T x 0) ^ 2 else 0

lemma summable_tail (R : ℝ) (T : Hil M →L[ℂ] Hil M) :
    Summable fun x : Site => if 4 * R < Site.norm (x - 0) then hsNorm (siteBlock M T x 0) ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (hasSum_column T 0).summable
  · split_ifs
    exacts [sq_nonneg _, le_rfl]
  · split_ifs
    exacts [le_rfl, sq_nonneg _]

/-- **For `j ≥ 3` only the tail of `T` enters** (proof of Lemma 20.5). -/
lemma colv_piece_tail_le (hr : 0 < r) (hj : 3 ≤ j)
    (hB : ∀ a b : Site × Fin M, ⟪basisVec a.1 a.2, B (basisVec b.1 b.2)⟫_ℂ =
      (ph q r a.1 - ph q r b.1) * wt j (Site.toE a.1 - Site.toE b.1) *
        ⟪basisVec a.1 a.2, T (basisVec b.1 b.2)⟫_ℂ) :
    colv B ≤ (2 * ‖q‖ * 2 ^ j / r) ^ 2 * tailcol (2 ^ (j - 3)) T := by
  rw [← colv_eq, tailcol, mul_left_comm, ← tsum_mul_left (a := (2 * ‖q‖ * 2 ^ j / r) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  refine Summable.tsum_le_tsum (fun x => ?_) (hasSum_column B 0).summable ((summable_tail _ T).mul_left _)
  rw [hsNorm_piece hB]
  by_cases h : wt j (Site.toE x) = 0
  · rw [h, mul_zero, norm_zero, sq, mul_zero, zero_mul]
    refine mul_nonneg (sq_nonneg _) ?_
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  have h1 := lt_norm_of_wt_ne (by omega) h
  have e : (4 : ℝ) * 2 ^ (j - 3) = 2 ^ (j - 1) := by
    rw [show j - 1 = (j - 3) + 2 by omega, pow_add]
    ring
  have h2 : 4 * (2 : ℝ) ^ (j - 3) < Site.norm (x - 0) := by
    rw [sub_zero, e]
    exact h1
  rw [ite_eq_left h2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_coef_le q hr j x) 2) (sq_nonneg _)

/-! ### Measurability -/

lemma entryMeasurable_adjoint {X : Type*} [MeasurableSpace X] {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T) :
    EntryMeasurable fun x => ContinuousLinearMap.adjoint (T x) := by
  intro a b
  have e : (fun x => ⟪basisVec a.1 a.2, ContinuousLinearMap.adjoint (T x) (basisVec b.1 b.2)⟫_ℂ) =
      fun x => starRingEnd ℂ ⟪basisVec b.1 b.2, T x (basisVec a.1 a.2)⟫_ℂ := by
    funext x
    rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  rw [e]
  exact Complex.continuous_conj.measurable.comp (hT b a)

lemma measurable_norm_sq_apply {X : Type*} [MeasurableSpace X] {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T)
    (v : Hil M) : Measurable fun x => ‖T x v‖ ^ 2 := by
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (F : Finset (Site × Fin M)) (x : X) => ∑ a ∈ F, ‖⟪basisVec a.1 a.2, T x v⟫_ℂ‖ ^ 2)
    (fun F => Finset.measurable_fun_sum _ fun a _ => ?_) (tendsto_pi_nhds.2 fun x => ?_)
  · have h := hT.form (basisVec a.1 a.2) v
    exact h.norm.pow_const 2
  have h := lp.hasSum_norm (p := 2) (by norm_num) (T x v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  refine HasSum.congr_fun h fun a => ?_
  rw [inner_basisVec_left]

lemma measurable_colv {X : Type*} [MeasurableSpace X] {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T) :
    Measurable fun x => colv (T x) :=
  (Finset.measurable_fun_sum _ fun _ _ => measurable_norm_sq_apply hT _).const_mul _

lemma integrable_colv {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T) {b : ℝ} (hb : ∀ x, ‖T x‖ ≤ b) :
    Integrable (fun x => colv (T x)) μ := by
  refine Integrable.of_bound (measurable_colv hT).aestronglyMeasurable (b ^ 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (colv_nonneg _)]
  exact colv_le_sq _ (hb x)

end QD.IncrementsCharacter
