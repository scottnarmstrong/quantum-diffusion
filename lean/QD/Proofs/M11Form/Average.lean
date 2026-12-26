module

public import QD.Proofs.M11Form.Calculus
public import QD.Defs.M11.Cube
public import QD.Lib.RealFactors
public import QD.Lib.SmoothForm
public import QD.Lib.CellAverage
public import QD.Lib.GridDiameter

/-!
# Lemma 16.5, Step 1: the sliding average and its transform on a cube

The centres of the averaging boxes which contain a site form a clipped box of side lengths at least `ℓ_J + 1`, so each weight is at
most `(ℓ_J + 1)^{-3}`; (G2) on these boxes gives the bounds for `T - Id` (with its commutators) and `ϖ - 𝟙`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M11Form

variable {Λ : Finset (Fin 3 → ℤ)} {ℓ n : ℕ} {c : Fin 3 → ℤ}

/-- The sites of `Λ` within `ℓ^∞` distance `ℓ` of `x`. -/
def nbhd (Λ : Finset (Fin 3 → ℤ)) (ℓ : ℕ) (x : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  Λ.filter fun y => supDist y x ≤ ℓ

/-- The real entries of the sliding average. -/
noncomputable def avgReal (Λ : Finset (Fin 3 → ℤ)) (ℓ : ℕ) (x y : Λ) : ℝ :=
  if supDist y.1 x.1 ≤ ℓ then ((nbhd Λ ℓ x.1).card : ℝ)⁻¹ else 0

lemma slidingAverage_apply (x y : Λ) : slidingAverage Λ ℓ x y = (avgReal Λ ℓ x y : ℂ) := by
  unfold slidingAverage avgReal nbhd
  split_ifs <;> simp

lemma avgReal_nonneg (x y : Λ) : 0 ≤ avgReal Λ ℓ x y := by
  unfold avgReal
  split_ifs
  · exact inv_nonneg.2 (Nat.cast_nonneg _)
  · exact le_rfl

lemma supDist_le_of_avgReal_ne_zero {x y : Λ} (h : avgReal Λ ℓ x y ≠ 0) : supDist x.1 y.1 ≤ ℓ := by
  unfold avgReal at h
  split_ifs at h with h1
  · rwa [QD.Lib.SupDist.supDist_comm]
  · exact absurd rfl h

/-- The clipped neighbourhood of a site of a cube is a box with sides between `ℓ + 1` and `2ℓ + 1`. -/
lemma nbhd_cube (hℓ : ℓ + 1 ≤ n) {x : Fin 3 → ℤ} (hx : x ∈ cube c n) :
    ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ nbhd (cube c n) ℓ x = box lo hi ∧
      ∀ i, (ℓ : ℤ) + 1 ≤ hi i + 1 - lo i ∧ hi i + 1 - lo i ≤ 2 * (ℓ : ℤ) + 1 := by
  have hx' : ∀ i, c i + 1 ≤ x i ∧ x i ≤ c i + n := fun i => by
    rw [cube, box, Finset.mem_Icc] at hx
    exact ⟨hx.1 i, hx.2 i⟩
  refine ⟨fun i => max (c i + 1) (x i - ℓ), fun i => min (c i + n) (x i + ℓ), fun i => ?_, ?_, fun i => ?_⟩
  · have := hx' i
    change max (c i + 1) (x i - ℓ) ≤ min (c i + n) (x i + ℓ)
    omega
  · ext y
    have hd : supDist y x ≤ ℓ ↔ ∀ i, (y i - x i).natAbs ≤ ℓ := by
      simp [supDist, Finset.sup_le_iff]
    simp only [nbhd, Finset.mem_filter, cube, box, Finset.mem_Icc, hd, Pi.le_def]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h1 i
        have := h3 i
        omega
      · have := h2 i
        have := h3 i
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
      · have := h1 i
        omega
      · have := h2 i
        omega
      · have := h1 i
        have := h2 i
        omega
  · have := hx' i
    change (ℓ : ℤ) + 1 ≤ min (c i + n) (x i + ℓ) + 1 - max (c i + 1) (x i - ℓ) ∧
      min (c i + n) (x i + ℓ) + 1 - max (c i + 1) (x i - ℓ) ≤ 2 * (ℓ : ℤ) + 1
    omega

lemma card_nbhd_cube (hℓ : ℓ + 1 ≤ n) {x : Fin 3 → ℤ} (hx : x ∈ cube c n) :
    (ℓ + 1) ^ 3 ≤ (nbhd (cube c n) ℓ x).card ∧ (nbhd (cube c n) ℓ x).card ≤ (2 * ℓ + 1) ^ 3 := by
  obtain ⟨lo, hi, -, he, hs⟩ := nbhd_cube hℓ hx
  have hcard : (box lo hi).card = ∏ i, (hi i + 1 - lo i).toNat := by
    rw [box, Pi.card_Icc]
    exact Finset.prod_congr rfl fun i _ => Int.card_Icc _ _
  rw [he, hcard]
  constructor
  · have h : ∏ _i : Fin 3, (ℓ + 1) ≤ ∏ i, (hi i + 1 - lo i).toNat :=
      Finset.prod_le_prod fun i _ => by
        have := (hs i).1
        omega
    simpa using h
  · have h : ∏ i, (hi i + 1 - lo i).toNat ≤ ∏ _i : Fin 3, (2 * ℓ + 1) :=
      Finset.prod_le_prod fun i _ => by
        have := (hs i).2
        omega
    simpa using h

/-- The neighbourhood is a box with sides at least `r`, for `r ≤ ℓ`. -/
lemma nbhd_sides (hℓ : ℓ + 1 ≤ n) {x : Fin 3 → ℤ} (hx : x ∈ cube c n) :
    IsBoxWithSidesAtLeast (ℓ : ℝ) (nbhd (cube c n) ℓ x) := by
  obtain ⟨lo, hi, hle, he, hs⟩ := nbhd_cube hℓ hx
  refine ⟨lo, hi, hle, he, fun i => ?_⟩
  have h : (ℓ : ℤ) ≤ boxSide lo hi i := by
    have := (hs i).1
    unfold boxSide
    omega
  exact_mod_cast h

lemma avgReal_row_sum (x : cube c n) : ∑ y, avgReal (cube c n) ℓ x y = 1 := by
  have hx : x.1 ∈ nbhd (cube c n) ℓ x.1 :=
    Finset.mem_filter.2 ⟨x.2, by rw [QD.Lib.Walk.supDist_self]; exact Nat.zero_le _⟩
  have h0 : ((nbhd (cube c n) ℓ x.1).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx)
  unfold avgReal
  rw [Finset.sum_coe_sort (cube c n)
      (fun y => if supDist y x.1 ≤ ℓ then ((nbhd (cube c n) ℓ x.1).card : ℝ)⁻¹ else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ h0

/-- A column sum of the sliding average, weighted by `f ≥ 0`, is at most `8` times the mean of `f` on the neighbourhood. -/
lemma sum_avgReal_col_le (hℓ : ℓ + 1 ≤ n) (y : cube c n) (f : cube c n → ℝ) (hf : ∀ x, 0 ≤ f x) {β : ℝ}
    (hβ : boxMean (nbhd (cube c n) ℓ y.1) f ≤ β) : ∑ x, f x * avgReal (cube c n) ℓ x y ≤ 8 * β := by
  set N := nbhd (cube c n) ℓ y.1 with hN
  set W := ∑ x ∈ Finset.univ.filter (fun x : cube c n => x.1 ∈ N), f x with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => hf x
  have hNc := card_nbhd_cube hℓ y.2
  have hN0 : (0 : ℝ) < N.card := Nat.cast_pos.2 ((pow_pos (Nat.succ_pos ℓ) 3).trans_le hNc.1)
  have hL : (0 : ℝ) < ((ℓ : ℝ) + 1) ^ 3 := by positivity
  have h1 : ∑ x, f x * avgReal (cube c n) ℓ x y ≤ (((ℓ : ℝ) + 1) ^ 3)⁻¹ * W := by
    rw [hW, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold avgReal
    by_cases h : supDist y.1 x.1 ≤ ℓ
    · have hx : x.1 ∈ N := by
        rw [hN]
        exact Finset.mem_filter.2 ⟨x.2, by rwa [QD.Lib.SupDist.supDist_comm]⟩
      rw [ite_eq_left h, ite_eq_left hx, mul_comm (((ℓ : ℝ) + 1) ^ 3)⁻¹]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ hL ?_) (hf x)
      exact_mod_cast (card_nbhd_cube hℓ x.2).1
    · rw [ite_eq_right h, mul_zero]
      refine mul_nonneg (inv_nonneg.2 hL.le) ?_
      split_ifs
      · exact hf x
      · exact le_rfl
  have h2 : W ≤ β * N.card := by
    have h := hβ
    unfold boxMean at h
    rwa [div_le_iff₀ hN0, ← hW] at h
  have h3 : (N.card : ℝ) ≤ 8 * ((ℓ : ℝ) + 1) ^ 3 := by
    have h : (N.card : ℝ) ≤ (2 * (ℓ : ℝ) + 1) ^ 3 := by exact_mod_cast hNc.2
    refine h.trans ?_
    have h' : (2 * (ℓ : ℝ) + 1) ^ 3 ≤ (2 * ((ℓ : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    exact h'.trans_eq (by ring)
  have hβ0 : 0 ≤ β := le_trans (div_nonneg hW0 (Nat.cast_nonneg _)) hβ
  refine h1.trans ?_
  rw [inv_mul_le_iff₀ hL]
  exact h2.trans ((mul_le_mul_of_nonneg_left h3 hβ0).trans_eq (by ring))

lemma sum_avgReal_col_le_eight (hℓ : ℓ + 1 ≤ n) (y : cube c n) : ∑ x, avgReal (cube c n) ℓ x y ≤ 8 := by
  have h := sum_avgReal_col_le hℓ y (fun _ => 1) (fun _ => zero_le_one) (β := 1) (by
    unfold boxMean
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    exact (Finset.mem_filter.1 hx).2)
  simpa using h

/-- `|υ - 1|² = |Im g - v_*|²/v_*²` is small on the mean where `g - msc(E+i0)` is. -/
lemma boxMean_massRatio_le {E A r : ℝ} (hE : |E| ≤ A) (hA : A < 2) (g : Λ → ℂ) {Q : Finset (Fin 3 → ℤ)}
    (h : rmsDeviation Q g (mscBoundary E) ≤ r) :
    boxMean Q (fun x => |massRatio g (vStarReal E) x - 1| ^ 2) ≤ (r / (√(4 - A ^ 2) / 2)) ^ 2 := by
  obtain ⟨hv0, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  have hvpos : 0 < (mscBoundary E).im := hv0.trans_le hv
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans h
  have hsq : boxMean Q (fun x => ‖g x - mscBoundary E‖ ^ 2) ≤ r ^ 2 := (Real.sqrt_le_iff.1 h).2
  have hpt : ∀ x : Λ, |massRatio g (vStarReal E) x - 1| ^ 2 ≤
      ‖g x - mscBoundary E‖ ^ 2 / (√(4 - A ^ 2) / 2) ^ 2 := by
    intro x
    rw [← div_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have e : massRatio g (vStarReal E) x - 1 = (g x - mscBoundary E).im / (mscBoundary E).im := by
      rw [massRatio, vStarReal, Complex.sub_im, sub_div, div_self hvpos.ne']
    rw [e, abs_div, abs_of_pos hvpos]
    exact div_le_div₀ (norm_nonneg _) (Complex.abs_im_le_norm _) hv0 hv
  have h1 : boxMean Q (fun x => |massRatio g (vStarReal E) x - 1| ^ 2) ≤
      boxMean Q (fun x => ‖g x - mscBoundary E‖ ^ 2) / (√(4 - A ^ 2) / 2) ^ 2 := by
    unfold boxMean
    rw [div_right_comm, Finset.sum_div _ _ ((√(4 - A ^ 2) / 2) ^ 2)]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [div_pow r]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

/-- The entries of `T - Id = diag(υ - 𝟙)𝒬`. -/
lemma slidingTransform_sub_one_apply (υ : Λ → ℝ) (x y : Λ) :
    (slidingTransform (slidingAverage Λ ℓ) υ - 1) x y = ((υ x - 1 : ℝ) : ℂ) * (avgReal Λ ℓ x y : ℂ) := by
  rw [slidingTransform, add_sub_cancel_left, Matrix.diagonal_mul, slidingAverage_apply]
  push_cast
  rfl

/-- The commutators of `T - Id` (proof of Lemma 16.5, "by its range and (16.9)"). -/
lemma dbd_slidingTransform_sub_one (hℓ : ℓ + 1 ≤ n) (a : cube c n → ℂ)
    (hnear : ∀ x y : cube c n, supDist x.1 y.1 ≤ ℓ → ‖a x - a y‖ ≤ 1) (υ : cube c n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hυ : ∀ y : cube c n, boxMean (nbhd (cube c n) ℓ y.1) (fun x => |υ x - 1| ^ 2) ≤ d ^ 2) :
    DBd a (slidingTransform (slidingAverage (cube c n) ℓ) υ - 1) (3 * d) := by
  refine dbd_of_weighted a _ (fun x => |υ x - 1|) (avgReal (cube c n) ℓ) (mul_nonneg (by norm_num) hd)
    avgReal_nonneg (fun x y => ?_) (fun x y h => hnear x y (supDist_le_of_avgReal_ne_zero h))
    (fun x => (avgReal_row_sum x).le) fun y => ?_
  · rw [slidingTransform_sub_one_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (avgReal_nonneg x y)]
  · refine (sum_avgReal_col_le hℓ y _ (fun x => sq_nonneg _) (hυ y)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- "Cauchy-Schwarz in each column gives the same bound on `‖ϖ - 𝟙‖_∞`" (proof of Lemma 16.5). -/
lemma norm_transposeSum_sub_one_le (hℓ : ℓ + 1 ≤ n) (υ : cube c n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hυ : ∀ y : cube c n, boxMean (nbhd (cube c n) ℓ y.1) (fun x => |υ x - 1| ^ 2) ≤ d ^ 2) (x : cube c n) :
    ‖transposeSum (slidingTransform (slidingAverage (cube c n) ℓ) υ) x - 1‖ ≤ 8 * d := by
  set q := avgReal (cube c n) ℓ with hq
  have e : transposeSum (slidingTransform (slidingAverage (cube c n) ℓ) υ) x - 1 =
      ∑ y, ((υ y - 1 : ℝ) : ℂ) * (q y x : ℂ) := by
    have h1 : ∑ y : cube c n, (1 : Matrix (cube c n) (cube c n) ℂ) y x = 1 := by
      simp [Matrix.one_apply]
    rw [← h1]
    simp only [transposeSum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      rw [← Matrix.sub_apply, slidingTransform_sub_one_apply]
  have h1 : ‖∑ y, ((υ y - 1 : ℝ) : ℂ) * (q y x : ℂ)‖ ≤ ∑ y, |υ y - 1| * q y x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (avgReal_nonneg y x)]
  have h2 : (∑ y, |υ y - 1| * q y x) ^ 2 ≤ (∑ y, q y x) * ∑ y, |υ y - 1| ^ 2 * q y x :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => avgReal_nonneg y x)
      (fun y _ => mul_nonneg (sq_nonneg _) (avgReal_nonneg y x)) fun y _ => le_of_eq (by ring)
  have h3 : (∑ y, q y x) * ∑ y, |υ y - 1| ^ 2 * q y x ≤ 8 * (8 * d ^ 2) :=
    mul_le_mul (sum_avgReal_col_le_eight hℓ x) (sum_avgReal_col_le hℓ x _ (fun y => sq_nonneg _) (hυ x))
      (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (avgReal_nonneg y x)) (by norm_num)
  rw [e]
  refine h1.trans (le_of_sq_le_sq (h2.trans (h3.trans_eq (by ring))) (mul_nonneg (by norm_num) hd))

/-- At a real energy the transform of (3.1) is (16.1) with `υ = Im g/v_*`. -/
lemma realT_eq_slidingTransform (𝒬 : Matrix Λ Λ ℂ) {s E A : ℝ} (hs : s < 1) (hE : |E| ≤ A) (hA : A < 2) (g : Λ → ℂ) :
    realT 𝒬 s E g = slidingTransform 𝒬 (massRatio g (vStarReal E)) := by
  obtain ⟨hv0, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  have he : √(4 - E ^ 2) / 2 = vStarReal E := by
    rw [vStarReal, QD.Lib.BranchRegularity.mscBoundary_im]
  have hpos : 0 < √(4 - E ^ 2) / 2 := by
    rw [he]
    exact hv0.trans_le hv
  rw [QD.Lib.Smooth.realT_eq 𝒬 hs hpos g, slidingTransform, he]
  simp only [massRatio, Complex.ofReal_sub, Complex.ofReal_one]

/-- The sliding average is a nonnegative average of range `3ℓ`. -/
lemma slidingAverage_facts (ℓ : ℕ) (c : Fin 3 → ℤ) (n : ℕ) :
    (∀ x y, (slidingAverage (cube c n) ℓ x y).im = 0 ∧ 0 ≤ (slidingAverage (cube c n) ℓ x y).re) ∧
      SiteHasRange (3 * (ℓ : ℝ)) (slidingAverage (cube c n) ℓ) ∧
      slidingAverage (cube c n) ℓ *ᵥ (fun _ => 1) = fun _ => 1 := by
  refine ⟨fun x y => ?_, fun x y h => ?_, funext fun x => ?_⟩
  · rw [slidingAverage_apply]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact avgReal_nonneg x y⟩
  · rw [slidingAverage_apply]
    by_contra h0
    have h1 := supDist_le_of_avgReal_ne_zero (ℓ := ℓ) (x := x) (y := y) fun hz => h0 (by rw [hz, Complex.ofReal_zero])
    have h2 : (supDist x.1 y.1 : ℝ) ≤ ℓ := by exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  · simp only [Matrix.mulVec, dotProduct, mul_one, slidingAverage_apply]
    exact_mod_cast avgReal_row_sum (ℓ := ℓ) x

/-- The cell average of a grid of level `ℓ` is a nonnegative average of range `3ℓ`. -/
lemma cellAverage_facts {𝒢 : Finpartition Λ} (h : IsGridOfLevel ℓ Λ 𝒢) :
    (∀ x y, (cellAverage 𝒢 x y).im = 0 ∧ 0 ≤ (cellAverage 𝒢 x y).re) ∧
      SiteHasRange (3 * (ℓ : ℝ)) (cellAverage 𝒢) ∧ cellAverage 𝒢 *ᵥ (fun _ => 1) = fun _ => 1 := by
  refine ⟨fun x y => ?_, fun x y hr => ?_, QD.Lib.cellAverage_mulVec_one 𝒢⟩
  · rw [QD.Lib.cellAverage_eq_cplx, cplx, Matrix.map_apply]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact QD.Lib.realAverage_nonneg 𝒢 x y⟩
  · unfold cellAverage
    refine ite_eq_right fun hp => ?_
    have hx : x.1 ∈ 𝒢.part x.1 := 𝒢.mem_part x.2
    have hy : y.1 ∈ 𝒢.part x.1 := by
      rw [hp]
      exact 𝒢.mem_part y.2
    have h1 : supDist x.1 y.1 ≤ M3.gridDiameter 𝒢 :=
      Finset.le_sup_of_le (𝒢.part_mem.2 x.2)
        (Finset.le_sup_of_le hx (Finset.le_sup (f := fun y' => supDist x.1 y') hy))
    have h2 : (supDist x.1 y.1 : ℝ) ≤ 3 * (ℓ : ℝ) := by
      exact_mod_cast h1.trans (QD.Lib.GridDiameter.gridDiameter_le h)
    linarith

end QD.M11Form
