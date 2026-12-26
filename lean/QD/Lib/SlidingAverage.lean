module

public import QD.Lib.RealFactors
public import QD.Lib.CellAverage
public import QD.Lib.GridDiameter
public import QD.Defs.M11.Cube

/-!
# Library: the sliding average on a cube (proof of Lemma 16.5)

The centres of the averaging boxes which contain a site form a clipped box of side lengths at least `ℓ + 1`, so each weight is at
most `(ℓ + 1)^{-3}`; the trace errors on these boxes; the sign, range and row sums of the sliding and the cell average.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.SlidingAverage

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

end QD.Lib.SlidingAverage
