module

public import QD.Proofs.PHomresp.Transform
public import QD.Lib.ResponseWeight
public import QD.Lib.SlidingAverage

/-!
# Proposition 16.3: the sliding transform against smooth fields

"`(Tᵗf_r)_x - ϖ_x f_r(x) = ∑_y 𝒬_{yx}(υ_y - 1)(f_r(y) - f_r(x))`. The right side has normalized norm at most `PJ/r` by
(16.9) and the bound `(PJ/r)(1 + |x|/r)^{-10}` on the differences"; "`T ū_r - υ ū_r = (υ - 𝟙)(𝒬ū_r - ū_r)`"; "the
difference from the sum against `υ` … is at most `PJ/r`".

With `κ` the bound of (16.9), `sup_x ∑_y 𝒬_{yx}|υ_y - 1|² ≤ κ`, and the rows of `𝒬` summing to one:
* `sum_upsilon_wt_le`: `∑_y |υ_y - 1|² wt(y) ≤ 2^{10} κ (1 + 2r)³`;
* `sum_source_sq_le`, `sum_transform_sq_le`, `norm_mass_sub_le`: the three estimates, for a field `F` whose differences at
  distance `ℓ` are at most `D wt`.
* `sqrt_sum_mulVec_le`: the `ℓ²` operator bound by `matOpNorm`.
-/

@[expose] public section

open scoped Matrix
open QD.Lib.SlidingAverage

namespace QD.PHomresp

open QD.Lib.ResponseWeight

/-- `|x - y| ≤ 3 |x - y|_∞`. -/
lemma site_norm_le_three_supDist (x y : Site) : Site.norm (x - y) ≤ 3 * (supDist x y : ℝ) := by
  have hc : ∀ i, ((x - y) i : ℝ) ^ 2 ≤ (supDist x y : ℝ) ^ 2 := fun i => by
    have h1 : (x i - y i).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
    have h2 : |((x - y) i : ℝ)| ≤ (supDist x y : ℝ) := by
      have : |((x - y) i : ℝ)| = ((x i - y i).natAbs : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply]
      rw [this]
      exact_mod_cast h1
    exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have hn : Site.norm (x - y) = √(∑ i, ((x - y) i : ℝ) ^ 2) := by
    rw [Site.norm, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hn]
  have hs : 0 ≤ 3 * (supDist x y : ℝ) := by positivity
  refine Real.sqrt_le_iff.2 ⟨hs, ?_⟩
  calc ∑ i, ((x - y) i : ℝ) ^ 2 ≤ ∑ _i : Fin 3, (supDist x y : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hc i
    _ = 3 * (supDist x y : ℝ) ^ 2 := by simp
    _ ≤ (3 * (supDist x y : ℝ)) ^ 2 := by nlinarith [sq_nonneg (supDist x y : ℝ)]

lemma wt_sq_le {r : ℝ} (hr : 0 < r) (x : Site) : wt r x ^ 2 ≤ wt r x := by
  have h0 := (wt_pos hr x).le
  have h1 := wt_le_one hr x
  nlinarith

/-- The `ℓ²` operator bound. -/
lemma sqrt_sum_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (φ : ι → ℂ) :
    √(∑ i, ‖(A *ᵥ φ) i‖ ^ 2) ≤ matOpNorm A * √(∑ i, ‖φ i‖ ^ 2) := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 φ)
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

section Slide

variable {c : Site} {n ℓ : ℕ}


lemma wt_le_of_avg {r : ℝ} (hr : 0 < r) (hℓ : 3 * (ℓ : ℝ) ≤ r) {x y : (cube c n)} (h : avgReal (cube c n) ℓ x y ≠ 0) :
    wt r x.1 ≤ 2 ^ 10 * wt r y.1 := by
  refine wt_le_mul hr ?_
  refine (site_norm_le_three_supDist _ _).trans ?_
  have := supDist_le_of_avgReal_ne_zero h
  calc 3 * (supDist x.1 y.1 : ℝ) ≤ 3 * (ℓ : ℝ) := by gcongr
    _ ≤ r := hℓ

/-- `∑_y |υ_y - 1|² wt(y) ≤ 2^{10} κ (1 + 2r)³`. -/
lemma sum_upsilon_wt_le {r κ : ℝ} (hr : 0 < r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ) (υ : (cube c n) → ℝ)
    (hκ : ∀ x : (cube c n), ∑ y, avgReal (cube c n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) :
    ∑ y : (cube c n), |υ y - 1| ^ 2 * wt r y.1 ≤ 2 ^ 10 * κ * (1 + 2 * r) ^ 3 := by
  calc ∑ y : (cube c n), |υ y - 1| ^ 2 * wt r y.1
      = ∑ y : (cube c n), ∑ x : (cube c n), avgReal (cube c n) ℓ y x * (|υ y - 1| ^ 2 * wt r y.1) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, avgReal_row_sum, one_mul]
    _ ≤ ∑ y : (cube c n), ∑ x : (cube c n), avgReal (cube c n) ℓ y x * (|υ y - 1| ^ 2 * (2 ^ 10 * wt r x.1)) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
        by_cases h : avgReal (cube c n) ℓ y x = 0
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_le_of_avg hr hℓ h) (sq_nonneg _))
            (avgReal_nonneg _ _)
    _ = 2 ^ 10 * ∑ x : (cube c n), wt r x.1 * ∑ y : (cube c n), avgReal (cube c n) ℓ y x * |υ y - 1| ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ ≤ 2 ^ 10 * ∑ x : (cube c n), wt r x.1 * κ := by
        gcongr with x
        · exact (wt_pos hr _).le
        · exact hκ x
    _ = 2 ^ 10 * κ * ∑ x ∈ (cube c n), wt r x := by
        rw [← Finset.sum_mul, Finset.sum_coe_sort (cube c n) (fun x => wt r x)]
        ring
    _ ≤ 2 ^ 10 * κ * (1 + 2 * r) ^ 3 := by
        gcongr
        exact sum_wt_le hr _

/-- Weighted Cauchy–Schwarz. -/
lemma norm_sum_wcs_le {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (a b : ι → ℂ) :
    ‖∑ i, (q i : ℂ) * a i * b i‖ ^ 2 ≤ (∑ i, q i * ‖a i‖ ^ 2) * ∑ i, q i * ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, (q i : ℂ) * a i * b i‖ ≤ ∑ i, √(q i) * ‖a i‖ * (√(q i) * ‖b i‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq i)]
    have : √(q i) * ‖a i‖ * (√(q i) * ‖b i‖) = √(q i) * √(q i) * ‖a i‖ * ‖b i‖ := by ring
    rw [this, Real.mul_self_sqrt (hq i)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(q i) * ‖a i‖) (fun i => √(q i) * ‖b i‖)
  have e : ∀ i (z : ℂ), (√(q i) * ‖z‖) ^ 2 = q i * ‖z‖ ^ 2 := fun i z => by
    rw [mul_pow, Real.sq_sqrt (hq i)]
  simp only [e] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- **The source term.** -/
lemma sum_source_sq_le {r κ D : ℝ} (hr : 0 < r) (υ : (cube c n) → ℝ)
    (hκ : ∀ x : (cube c n), ∑ y, avgReal (cube c n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) (hκ0 : 0 ≤ κ) (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist y x ≤ ℓ → ‖F y - F x‖ ≤ D * wt r y) :
    ∑ x : (cube c n), ‖((slidingTransform (slidingAverage (cube c n) ℓ) υ)ᵀ *ᵥ fun z => F z.1) x -
        transposeSum (slidingTransform (slidingAverage (cube c n) ℓ) υ) x * F x.1‖ ^ 2 ≤ κ * D ^ 2 * (1 + 2 * r) ^ 3 := by
  have hpt : ∀ x : (cube c n), ‖((slidingTransform (slidingAverage (cube c n) ℓ) υ)ᵀ *ᵥ fun z => F z.1) x -
      transposeSum (slidingTransform (slidingAverage (cube c n) ℓ) υ) x * F x.1‖ ^ 2 ≤
      κ * ∑ y : (cube c n), avgReal (cube c n) ℓ y x * (D * wt r y.1) ^ 2 := by
    intro x
    rw [source_sub_mass]
    have e : ∀ y : (cube c n), ((υ y : ℂ) - 1) * slidingAverage (cube c n) ℓ y x * (F y.1 - F x.1) =
        (avgReal (cube c n) ℓ y x : ℂ) * ((υ y : ℂ) - 1) * (F y.1 - F x.1) := fun y => by
      rw [slidingAverage_apply]
      ring
    simp only [e]
    refine (norm_sum_wcs_le _ (fun y => avgReal_nonneg _ _) _ _).trans ?_
    have h1 : ∑ y : (cube c n), avgReal (cube c n) ℓ y x * ‖(υ y : ℂ) - 1‖ ^ 2 ≤ κ := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hκ x)
      congr 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ∑ y : (cube c n), avgReal (cube c n) ℓ y x * ‖F y.1 - F x.1‖ ^ 2 ≤ ∑ y : (cube c n), avgReal (cube c n) ℓ y x * (D * wt r y.1) ^ 2 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h : avgReal (cube c n) ℓ y x = 0
      · rw [h, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (avgReal_nonneg _ _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hF x.1 y.1 (supDist_le_of_avgReal_ne_zero h)) 2
    have h3 : 0 ≤ ∑ y : (cube c n), avgReal (cube c n) ℓ y x * ‖F y.1 - F x.1‖ ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (avgReal_nonneg _ _) (sq_nonneg _)
    calc _ ≤ κ * ∑ y : (cube c n), avgReal (cube c n) ℓ y x * ‖F y.1 - F x.1‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hκ0
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h4 : ∑ y : (cube c n), ∑ x : (cube c n), avgReal (cube c n) ℓ y x * (D * wt r y.1) ^ 2 ≤ D ^ 2 * ∑ y ∈ (cube c n), wt r y := by
    rw [← Finset.sum_coe_sort (cube c n) (fun y => wt r y), Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul, avgReal_row_sum, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (wt_sq_le hr _) (sq_nonneg _)
  calc κ * ∑ y : (cube c n), ∑ x : (cube c n), avgReal (cube c n) ℓ y x * (D * wt r y.1) ^ 2 ≤ κ * (D ^ 2 * ∑ y ∈ (cube c n), wt r y) :=
        mul_le_mul_of_nonneg_left h4 hκ0
    _ ≤ κ * (D ^ 2 * (1 + 2 * r) ^ 3) := by gcongr; exact sum_wt_le hr _
    _ = _ := by ring

lemma mulVec_slidingTransform_sub (υ : (cube c n) → ℝ) (f : (cube c n) → ℂ) (y : (cube c n)) :
    (slidingTransform (slidingAverage (cube c n) ℓ) υ *ᵥ f) y - (υ y : ℂ) * f y =
      ((υ y : ℂ) - 1) * ∑ x : (cube c n), (avgReal (cube c n) ℓ y x : ℂ) * (f x - f y) := by
  have hrow : ∑ x : (cube c n), (avgReal (cube c n) ℓ y x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, avgReal_row_sum, Complex.ofReal_one]
  have e : (slidingTransform (slidingAverage (cube c n) ℓ) υ *ᵥ f) y = f y + ((υ y : ℂ) - 1) * ∑ x, (avgReal (cube c n) ℓ y x : ℂ) * f x := by
    simp only [Matrix.mulVec, dotProduct, slidingTransform_apply, slidingAverage_apply, add_mul, Finset.sum_add_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow]
  ring

lemma supDist_comm' (x y : Site) : supDist x y = supDist y x := by
  unfold supDist
  congr 1
  funext i
  rw [← Int.natAbs_neg, neg_sub]

lemma norm_avg_diff_le {r D : ℝ} (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist x y ≤ ℓ → ‖F x - F y‖ ≤ D * wt r y) (y : (cube c n)) :
    ‖∑ x : (cube c n), (avgReal (cube c n) ℓ y x : ℂ) * (F x.1 - F y.1)‖ ≤ D * wt r y.1 := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : (cube c n), ‖(avgReal (cube c n) ℓ y x : ℂ) * (F x.1 - F y.1)‖ ≤ ∑ x : (cube c n), avgReal (cube c n) ℓ y x * (D * wt r y.1) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (avgReal_nonneg _ _)]
        by_cases h : avgReal (cube c n) ℓ y x = 0
        · rw [h, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (hF x.1 y.1 ?_) (avgReal_nonneg _ _)
          rw [supDist_comm']
          exact supDist_le_of_avgReal_ne_zero h
    _ = D * wt r y.1 := by rw [← Finset.sum_mul, avgReal_row_sum, one_mul]

/-- **`T F - υ F`.** -/
lemma sum_transform_sq_le {r κ D : ℝ} (hr : 0 < r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ) (υ : (cube c n) → ℝ)
    (hκ : ∀ x : (cube c n), ∑ y, avgReal (cube c n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist x y ≤ ℓ → ‖F x - F y‖ ≤ D * wt r y) :
    ∑ y : (cube c n), ‖(slidingTransform (slidingAverage (cube c n) ℓ) υ *ᵥ fun z => F z.1) y - (υ y : ℂ) * F y.1‖ ^ 2 ≤
      D ^ 2 * (2 ^ 10 * κ * (1 + 2 * r) ^ 3) := by
  have hpt : ∀ y : (cube c n), ‖(slidingTransform (slidingAverage (cube c n) ℓ) υ *ᵥ fun z => F z.1) y - (υ y : ℂ) * F y.1‖ ^ 2 ≤
      D ^ 2 * (|υ y - 1| ^ 2 * wt r y.1) := by
    intro y
    rw [mulVec_slidingTransform_sub]
    have hs := norm_avg_diff_le F hF y
    rw [norm_mul, mul_pow]
    have h1 : ‖(υ y : ℂ) - 1‖ = |υ y - 1| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    calc |υ y - 1| ^ 2 * ‖∑ x : (cube c n), (avgReal (cube c n) ℓ y x : ℂ) * (F x.1 - F y.1)‖ ^ 2 ≤ |υ y - 1| ^ 2 * (D * wt r y.1) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (sq_nonneg _)
      _ ≤ |υ y - 1| ^ 2 * (D ^ 2 * wt r y.1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_sq_le hr _) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_upsilon_wt_le hr hℓ hκ0 υ hκ) (sq_nonneg _)

/-- **The two masses against a smooth field.** -/
lemma norm_mass_sub_le {r κ D : ℝ} (hr : 0 < r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ) (hD : 0 ≤ D) (υ : (cube c n) → ℝ)
    (hκ : ∀ x : (cube c n), ∑ y, avgReal (cube c n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist x y ≤ ℓ → ‖F x - F y‖ ≤ D * wt r y) :
    ‖∑ x : (cube c n), transposeSum (slidingTransform (slidingAverage (cube c n) ℓ) υ) x * F x.1 - ∑ x : (cube c n), (υ x : ℂ) * F x.1‖ ≤
      D * (√(2 ^ 10 * κ * (1 + 2 * r) ^ 3) * √((1 + 2 * r) ^ 3)) := by
  set T := slidingTransform (slidingAverage (cube c n) ℓ) υ
  -- `∑ ϖ F = ∑ (T F)`
  have e1 : ∑ x : (cube c n), transposeSum T x * F x.1 = ∑ y : (cube c n), (T *ᵥ fun z => F z.1) y := by
    simp only [transposeSum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e1, ← Finset.sum_sub_distrib]
  have hpt : ∀ y : (cube c n), ‖(T *ᵥ fun z => F z.1) y - (υ y : ℂ) * F y.1‖ ≤ D * (|υ y - 1| * wt r y.1) := by
    intro y
    rw [mulVec_slidingTransform_sub]
    have hs := norm_avg_diff_le F hF y
    rw [norm_mul]
    have h1 : ‖(υ y : ℂ) - 1‖ = |υ y - 1| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    calc |υ y - 1| * ‖∑ x : (cube c n), (avgReal (cube c n) ℓ y x : ℂ) * (F x.1 - F y.1)‖ ≤ |υ y - 1| * (D * wt r y.1) :=
          mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hpt y).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hD
  -- Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : (cube c n) => |υ y - 1| * √(wt r y.1))
    (fun y : (cube c n) => √(wt r y.1))
  have e2 : ∀ y : (cube c n), |υ y - 1| * √(wt r y.1) * √(wt r y.1) = |υ y - 1| * wt r y.1 := fun y => by
    rw [mul_assoc, Real.mul_self_sqrt (wt_pos hr _).le]
  have e3 : ∀ y : (cube c n), (|υ y - 1| * √(wt r y.1)) ^ 2 = |υ y - 1| ^ 2 * wt r y.1 := fun y => by
    rw [mul_pow, Real.sq_sqrt (wt_pos hr _).le]
  have e4 : ∀ y : (cube c n), √(wt r y.1) ^ 2 = wt r y.1 := fun y => Real.sq_sqrt (wt_pos hr _).le
  simp only [e2, e3, e4] at hcs
  have hA := sum_upsilon_wt_le hr hℓ hκ0 υ hκ
  have hB : ∑ y : (cube c n), wt r y.1 ≤ (1 + 2 * r) ^ 3 := by
    rw [Finset.sum_coe_sort (cube c n) (fun y => wt r y)]
    exact sum_wt_le hr _
  have h0 : 0 ≤ ∑ y : (cube c n), |υ y - 1| * wt r y.1 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (wt_pos hr _).le
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
  have h5 : 0 ≤ ∑ y : (cube c n), |υ y - 1| ^ 2 * wt r y.1 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (wt_pos hr _).le
  have h6 : 0 ≤ ∑ y : (cube c n), wt r y.1 := Finset.sum_nonneg fun y _ => (wt_pos hr _).le
  exact mul_le_mul hA hB h6 (by positivity)

end Slide

end QD.PHomresp
