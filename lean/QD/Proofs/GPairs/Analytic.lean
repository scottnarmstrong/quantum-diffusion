module

public import QD.Lib.Walk
public import QD.Lib.Box
public import QD.Lib.SupDist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.Interval

/-!
# Lemma 9.13: the lower bound for the walk potential

For `w ≥ 0` with `w/I + k²(1 - S)w = 𝟙_{A'}`, `A' ⊆ R` a box of sides at most `2k`: a cutoff tested against
`f²/(w + ε)`, the bond identity and the Poincaré inequality on `R` give `∑_{A''} w ≥ c₁k³` for all dense `A', A'' ⊆ R`.
-/

public section

namespace QD.GPairs

/-- The maximum principle for `μ - P`, with `P` stochastic and `μ > 1`. -/
lemma nonneg_of_walk_nonneg {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hnn : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) {μ : ℝ} (hμ : 1 < μ) (v : n → ℝ) (h : ∀ x, 0 ≤ μ * v x - ∑ y, P x y * v y)
    (x : n) : 0 ≤ v x := by
  obtain ⟨x₀, -, hmin⟩ := Finset.exists_min_image Finset.univ v ⟨x, Finset.mem_univ x⟩
  refine le_trans ?_ (hmin x (Finset.mem_univ x))
  have h1 : v x₀ ≤ ∑ y, P x₀ y * v y := by
    calc v x₀ = ∑ y, P x₀ y * v x₀ := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ ∑ y, P x₀ y * v y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmin y (Finset.mem_univ y)) (hnn x₀ y)
  have h2 : 0 ≤ (μ - 1) * v x₀ := by
    have := h x₀
    linarith
  exact nonneg_of_mul_nonneg_right h2 (by linarith)

/-- Summation by parts for a symmetric kernel, with the bond identity of the proof of Lemma 9.13 for the test
function `f²/v`. -/
lemma two_mul_sum_test {n : Type*} [Fintype n] (P : Matrix n n ℝ) (hsymm : ∀ x y, P x y = P y x) (v f : n → ℝ)
    (hv : ∀ x, 0 < v x) :
    2 * ∑ x, (∑ y, P x y * (v x - v y)) * (f x ^ 2 / v x) =
      (∑ x, ∑ y, P x y * (f x - f y) ^ 2) -
        ∑ x, ∑ y, P x y * ((f x * v y - f y * v x) ^ 2 / (v x * v y)) := by
  have h1 : ∑ x, (∑ y, P x y * (v x - v y)) * (f x ^ 2 / v x) =
      ∑ x, ∑ y, P x y * (v x - v y) * (f x ^ 2 / v x) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
  have h2 : ∑ x, ∑ y, P x y * (v x - v y) * (f x ^ 2 / v x) =
      ∑ x, ∑ y, P x y * (v y - v x) * (f y ^ 2 / v y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsymm]
  rw [h1, two_mul]
  nth_rewrite 2 [h2]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have := (hv x).ne'
  have := (hv y).ne'
  field_simp
  ring

/-- On a bond the square of the identity dominates the squared increment of `log`. -/
lemma sq_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) ^ 2 ≤ (b - a) ^ 2 / (a * b) := by
  set t := (Real.log a - Real.log b) / 2 with ht
  have h1 : |t| ≤ |Real.sinh t| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg t)
  have hab : Real.exp (2 * t) = a / b := by
    rw [show 2 * t = Real.log a - Real.log b by rw [ht]; ring, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  have h2 : (2 * Real.sinh t) ^ 2 = (b - a) ^ 2 / (a * b) := by
    have e1 : (2 * Real.sinh t) ^ 2 = Real.exp (2 * t) - 2 + (Real.exp (2 * t))⁻¹ := by
      have e2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
        rw [sq, ← Real.exp_add, two_mul]
      rw [Real.sinh_eq, Real.exp_neg, e2]
      have := (Real.exp_pos t).ne'
      field_simp
      ring
    rw [e1, hab]
    field_simp
    ring
  have h3 := sq_le_sq.2 h1
  have h4 : (Real.log a - Real.log b) ^ 2 = 4 * t ^ 2 := by
    rw [ht]
    ring
  rw [← h2, h4]
  nlinarith

/-- The cutoff of the proof of Lemma 9.13: one on the box, supported within distance `k`, with increments at
most `1/k`. -/
lemma exists_cutoff (lo hi : Fin 3 → ℤ) {k : ℕ} (hk : 1 ≤ k) (hside : ∀ j, boxSide lo hi j ≤ 2 * (k : ℤ)) :
    ∃ f : (Fin 3 → ℤ) → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ box lo hi, f x = 1) ∧
      (∀ x y, supDist x y ≤ 1 → |f x - f y| ≤ (k : ℝ)⁻¹) ∧
      ∃ T : Finset (Fin 3 → ℤ), T.card ≤ (4 * k) ^ 3 ∧ ∀ x, f x ≠ 0 → x ∈ T := by
  set d : (Fin 3 → ℤ) → ℕ := fun x => Finset.univ.sup fun j => (max (lo j - x j) (x j - hi j)).toNat with hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlip : ∀ x y, supDist x y ≤ 1 → d x ≤ d y + 1 := by
    intro x y hxy
    refine Finset.sup_le fun j _ => ?_
    have h1 : (max (lo j - y j) (y j - hi j)).toNat ≤ d y :=
      Finset.le_sup (f := fun j => (max (lo j - y j) (y j - hi j)).toNat) (Finset.mem_univ j)
    have h2 : (x j - y j).natAbs ≤ supDist x y :=
      Finset.le_sup (f := fun j => (x j - y j).natAbs) (Finset.mem_univ j)
    omega
  refine ⟨fun x => max 0 (1 - (d x : ℝ) / k), fun x => le_max_left _ _, fun x => ?_, fun x hx => ?_,
    fun x y hxy => ?_, box (fun j => lo j - k) (fun j => hi j + k), ?_, fun x hx => ?_⟩
  · refine max_le zero_le_one (sub_le_self _ ?_)
    positivity
  · have h0 : d x = 0 := by
      refine Nat.le_zero.1 (Finset.sup_le fun j _ => ?_)
      have := (QD.Lib.Box.mem_box_iff lo hi x).1 hx j
      omega
    simp [h0]
  · have h1 : (d x : ℝ) ≤ d y + 1 := by exact_mod_cast hlip x y hxy
    have h2 : (d y : ℝ) ≤ d x + 1 := by
      exact_mod_cast hlip y x (QD.Lib.SupDist.supDist_comm x y ▸ hxy)
    have h3 : |(1 - (d x : ℝ) / k) - (1 - (d y : ℝ) / k)| ≤ (k : ℝ)⁻¹ := by
      rw [show (1 - (d x : ℝ) / k) - (1 - (d y : ℝ) / k) = ((d y : ℝ) - d x) / k by ring, abs_div,
        abs_of_pos hk0, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hk0.le
    dsimp only
    rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ 0).trans h3
  · rw [box, Pi.card_Icc]
    refine (Finset.prod_le_pow_card _ _ (4 * k) fun j _ => ?_).trans_eq (by simp)
    have := hside j
    unfold boxSide at this
    rw [Int.card_Icc]
    omega
  · have h1 : d x < k := by
      by_contra h
      refine hx (max_eq_left (sub_nonpos.2 ((one_le_div hk0).2 ?_)))
      exact_mod_cast not_lt.1 h
    refine (QD.Lib.Box.mem_box_iff _ _ x).2 fun j => ?_
    have h2 : (max (lo j - x j) (x j - hi j)).toNat ≤ d x :=
      Finset.le_sup (f := fun j => (max (lo j - x j) (x j - hi j)).toNat) (Finset.mem_univ j)
    omega

variable {Λ : Finset (Fin 3 → ℤ)} {cd : Cond}

/-- The zero-order term and the cutoff energy (proof of Lemma 9.13) are `O(k³)` and `O(k)`. -/
lemma cutoff_bounds (hc : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (lo hi : Fin 3 → ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hside : ∀ j, boxSide lo hi j ≤ 2 * (k : ℤ)) :
    ∃ f : Λ → ℝ, (∀ x : Λ, x.1 ∈ box lo hi → f x = 1) ∧ (∑ x, f x ^ 2 ≤ 64 * (k : ℝ) ^ 3) ∧
      ∑ x, ∑ y, walkMatrix cd Λ x y * (f x - f y) ^ 2 ≤ 128 * (k : ℝ) := by
  obtain ⟨f, hf0, hf1, hone, hlip, T, hT, hsupp⟩ := exists_cutoff lo hi hk hside
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set χ : Λ → ℝ := fun x => if x.1 ∈ T then 1 else 0 with hχ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => by
    simp only [hχ]
    split_ifs <;> norm_num
  have hχsum : ∑ x, χ x ≤ 64 * (k : ℝ) ^ 3 := by
    have h1 : (Finset.univ.filter fun x : Λ => x.1 ∈ T).card ≤ T.card :=
      Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.1 hx).2) Subtype.val_injective.injOn
    simp only [hχ, Finset.sum_boole]
    refine (Nat.cast_le.2 (h1.trans hT)).trans_eq ?_
    push_cast
    ring
  have hfχ : ∀ x : Λ, f x.1 ≠ 0 → χ x = 1 := fun x hx => ite_eq_left (hsupp _ hx)
  refine ⟨fun x => f x.1, fun x hx => hone _ hx, ?_, ?_⟩
  · refine (Finset.sum_le_sum fun x _ => ?_).trans hχsum
    rcases eq_or_ne (f x.1) 0 with h | h
    · simpa [h] using hχ0 x
    · rw [hfχ x h]
      exact pow_le_one₀ (hf0 _) (hf1 _)
  · have hbond : ∀ x y : Λ, walkMatrix cd Λ x y * (f x.1 - f y.1) ^ 2 ≤
        walkMatrix cd Λ x y * (χ x * ((k : ℝ)⁻¹) ^ 2) + walkMatrix cd Λ x y * (χ y * ((k : ℝ)⁻¹) ^ 2) := by
      intro x y
      rcases eq_or_ne (walkMatrix cd Λ x y) 0 with h | h
      · simp [h]
      rw [← mul_add, ← add_mul]
      refine mul_le_mul_of_nonneg_left ?_ (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)
      have h1 := hlip _ _ (QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y h)
      have h2 : (f x.1 - f y.1) ^ 2 ≤ ((k : ℝ)⁻¹) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rcases eq_or_ne (f x.1) 0 with hx | hx
      · rcases eq_or_ne (f y.1) 0 with hy | hy
        · rw [hx, hy, sub_self, zero_pow two_ne_zero]
          exact mul_nonneg (add_nonneg (hχ0 x) (hχ0 y)) (sq_nonneg _)
        · refine h2.trans (le_mul_of_one_le_left (sq_nonneg _) ?_)
          rw [hfχ y hy]
          linarith [hχ0 x]
      · refine h2.trans (le_mul_of_one_le_left (sq_nonneg _) ?_)
        rw [hfχ x hx]
        linarith [hχ0 y]
    have hrow : ∑ x, ∑ y, walkMatrix cd Λ x y * (χ x * ((k : ℝ)⁻¹) ^ 2) = (∑ x, χ x) * ((k : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]
    have hcol : ∑ x, ∑ y, walkMatrix cd Λ x y * (χ y * ((k : ℝ)⁻¹) ^ 2) =
        ∑ x, ∑ y, walkMatrix cd Λ x y * (χ x * ((k : ℝ)⁻¹) ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [QD.Lib.Walk.walkMatrix_symm]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hbond x y).trans ?_
    simp only [Finset.sum_add_distrib]
    rw [hcol, hrow]
    have h3 := mul_le_mul_of_nonneg_right hχsum (sq_nonneg ((k : ℝ)⁻¹))
    have h4 : 64 * (k : ℝ) ^ 3 * ((k : ℝ)⁻¹) ^ 2 = 64 * k := by
      field_simp
    linarith

/-- The two bounds of the proof of Lemma 9.13, uniformly in `ε > 0`. -/
lemma energy_bounds (hc : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (lo hi : Fin 3 → ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hside : ∀ j, boxSide lo hi j ≤ 2 * (k : ℤ)) {κ I : ℝ} (hκ : 0 < κ) (hI : κ ≤ I)
    (R A' : Finset Λ) (hR : ∀ x : Λ, x ∈ R → x.1 ∈ box lo hi) (hA' : A' ⊆ R) (w : Λ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (heq : ∀ x, w x / I + (k : ℝ) ^ 2 * ∑ y, walkMatrix cd Λ x y * (w x - w y) = if x ∈ A' then 1 else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ x ∈ A', (w x + ε)⁻¹ ≤ (64 / κ + 64) * (k : ℝ) ^ 3 ∧
      ∑ x ∈ R, ∑ y ∈ R, walkMatrix cd Λ x y * (Real.log (w x + ε) - Real.log (w y + ε)) ^ 2 ≤
        2 * (64 / κ + 64) * k := by
  obtain ⟨f, hf1, hf2, hfE⟩ := cutoff_bounds (Λ := Λ) hc hdeg lo hi hk hside
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hI0 : 0 < I := hκ.trans_le hI
  set v : Λ → ℝ := fun x => w x + ε with hv
  have hv0 : ∀ x, 0 < v x := fun x => add_pos_of_nonneg_of_pos (hw x) hε
  set P := walkMatrix cd Λ with hP
  have hPnn : ∀ x y, 0 ≤ P x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  set D := ∑ x, ∑ y, P x y * ((f x * v y - f y * v x) ^ 2 / (v x * v y)) with hD
  have hDterm : ∀ x y, 0 ≤ P x y * ((f x * v y - f y * v x) ^ 2 / (v x * v y)) := fun x y =>
    mul_nonneg (hPnn x y) (div_nonneg (sq_nonneg _) (mul_nonneg (hv0 x).le (hv0 y).le))
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hDterm x y
  have htest := two_mul_sum_test P QD.Lib.Walk.walkMatrix_symm v f hv0
  rw [← hD] at htest
  have hsum : (∑ x ∈ A', (v x)⁻¹) =
      (∑ x, w x / I * (f x ^ 2 / v x)) + (k : ℝ) ^ 2 * ∑ x, (∑ y, P x y * (v x - v y)) * (f x ^ 2 / v x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h1 : ∑ x ∈ A', (v x)⁻¹ = ∑ x, (if x ∈ A' then (1 : ℝ) else 0) * (f x ^ 2 / v x) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hf1 x (hR x (hA' hx)), one_pow, one_div]
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : ∑ y, P x y * (v x - v y) = ∑ y, P x y * (w x - w y) :=
      Finset.sum_congr rfl fun y _ => by
        rw [hv]
        ring
    rw [← heq x, h2]
    ring
  have hzero : ∑ x, w x / I * (f x ^ 2 / v x) ≤ 64 / κ * (k : ℝ) ^ 3 := by
    have h1 : ∀ x, w x / I * (f x ^ 2 / v x) ≤ f x ^ 2 / κ := by
      intro x
      have h2 : w x / v x ≤ 1 := (div_le_one (hv0 x)).2 (le_add_of_nonneg_right hε.le)
      have h3 : w x / I * (f x ^ 2 / v x) = w x / v x * (f x ^ 2 / I) := by
        ring
      rw [h3]
      refine (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) hI0.le) h2).trans ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) hκ hI
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hf2 hκ.le
  have hmain : (∑ x ∈ A', (v x)⁻¹) + (k : ℝ) ^ 2 / 2 * D ≤ (64 / κ + 64) * (k : ℝ) ^ 3 := by
    have h1 : (k : ℝ) ^ 2 * (∑ x, (∑ y, P x y * (v x - v y)) * (f x ^ 2 / v x)) + (k : ℝ) ^ 2 / 2 * D =
        (k : ℝ) ^ 2 / 2 * ∑ x, ∑ y, P x y * (f x - f y) ^ 2 := by
      linear_combination ((k : ℝ) ^ 2 / 2) * htest
    have h2 := mul_le_mul_of_nonneg_left hfE (show (0 : ℝ) ≤ (k : ℝ) ^ 2 / 2 by positivity)
    have h3 : (k : ℝ) ^ 2 / 2 * (128 * k) = 64 * (k : ℝ) ^ 3 := by ring
    rw [hsum]
    linarith
  have hA0 : 0 ≤ ∑ x ∈ A', (v x)⁻¹ := Finset.sum_nonneg fun x _ => (inv_pos.2 (hv0 x)).le
  have hkD : 0 ≤ (k : ℝ) ^ 2 / 2 * D := mul_nonneg (by positivity) hD0
  refine ⟨by linarith, ?_⟩
  have hDk : D ≤ 2 * (64 / κ + 64) * k := by
    have h1 : (k : ℝ) ^ 2 / 2 * D ≤ (k : ℝ) ^ 2 / 2 * (2 * (64 / κ + 64) * k) := by
      have : (k : ℝ) ^ 2 / 2 * (2 * (64 / κ + 64) * k) = (64 / κ + 64) * (k : ℝ) ^ 3 := by ring
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  refine le_trans ?_ hDk
  have h1 : ∑ x ∈ R, ∑ y ∈ R, P x y * (Real.log (v x) - Real.log (v y)) ^ 2 ≤
      ∑ x ∈ R, ∑ y ∈ R, P x y * ((f x * v y - f y * v x) ^ 2 / (v x * v y)) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hPnn x y)
    rw [hf1 x (hR x hx), hf1 y (hR y hy), one_mul, one_mul]
    exact sq_log_sub_le (hv0 x) (hv0 y)
  refine h1.trans ?_
  refine (Finset.sum_le_sum fun x _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun x _ _ =>
      Finset.sum_nonneg fun y _ => hDterm x y)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun y _ _ => hDterm x y

/-- Chebyshev's inequality for a set of sites on which a function exceeds a level. -/
lemma card_mul_le_sum {α : Type*} {B R : Finset α} (hB : B ⊆ R) {h : α → ℝ} (h0 : ∀ x ∈ R, 0 ≤ h x) {t : ℝ}
    (ht : ∀ x ∈ B, t ≤ h x) : B.card * t ≤ ∑ x ∈ R, h x := by
  rw [← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum B h t ht).trans (Finset.sum_le_sum_of_subset_of_nonneg hB fun x hx _ => h0 x hx)

/-- The level-set argument of the proof of Lemma 9.13: a lower level which holds on all but a quarter of a
dense set. -/
lemma level_bound {α : Type*} [DecidableEq α] {R A' A'' : Finset α} (hA' : A' ⊆ R) (hA'' : A'' ⊆ R) (v g : α → ℝ)
    (hv : ∀ x, 0 < v x) (hg : ∀ x, g x = Real.log (v x)) (gbar : ℝ) {ρ N C₁ C₂ : ℝ} (hρ : 0 < ρ) (hN : 0 < N)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hcard' : ρ * N ≤ A'.card) (hcard'' : ρ * N ≤ A''.card)
    (h1 : ∑ x ∈ A', (v x)⁻¹ ≤ C₁ * N) (h2 : ∑ x ∈ R, (g x - gbar) ^ 2 ≤ C₂ * N) :
    ∃ G ⊆ A'', ρ * N / 2 ≤ G.card ∧ ∀ x ∈ G, ρ / (2 * C₁) * Real.exp (-2 * √(4 * C₂ / ρ)) ≤ v x := by
  set L := √(4 * C₂ / ρ) with hL
  have hL2 : L ^ 2 = 4 * C₂ / ρ := Real.sq_sqrt (by positivity)
  have hL0 : 0 < L := Real.sqrt_pos.2 (by positivity)
  set t₀ := ρ / (2 * C₁) with ht₀
  have ht0 : 0 < t₀ := by positivity
  have hdev : ∀ B : Finset α, B ⊆ R → (∀ x ∈ B, L ^ 2 ≤ (g x - gbar) ^ 2) → (B.card : ℝ) ≤ ρ * N / 4 := by
    intro B hB hfar
    have h := (card_mul_le_sum hB (fun x _ => sq_nonneg (g x - gbar)) hfar).trans h2
    rw [hL2] at h
    have h3 : (B.card : ℝ) * (4 * C₂ / ρ) = B.card * 4 / ρ * C₂ := by ring
    have h4 : C₂ * N = N * C₂ := mul_comm _ _
    rw [h3, h4] at h
    have h5 := le_of_mul_le_mul_right h hC₂
    rw [div_le_iff₀ hρ] at h5
    linarith
  -- a positive fraction of `A'` has `v ≥ t₀`
  set T := A'.filter fun x => t₀ ≤ v x with hT
  have hTcard : ρ * N / 2 ≤ T.card := by
    have h3 := card_mul_le_sum (Finset.filter_subset (fun x => ¬ t₀ ≤ v x) A') (h := fun x => (v x)⁻¹)
      (fun x _ => (inv_pos.2 (hv x)).le) (t := t₀⁻¹) fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        exact (inv_le_inv₀ ht0 (hv x)).2 (le_of_not_ge this)
    have h4 := h3.trans h1
    have h5 : t₀⁻¹ = 2 / ρ * C₁ := by
      rw [ht₀]
      field_simp
    have h6 : ((A'.filter fun x => ¬ t₀ ≤ v x).card : ℝ) * (2 / ρ) ≤ N := by
      refine le_of_mul_le_mul_right ?_ hC₁
      rw [h5] at h4
      linear_combination h4
    have h7 : ((A'.filter fun x => ¬ t₀ ≤ v x).card : ℝ) ≤ ρ * N / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hρ] at h6
      linarith
    have h8 : (T.card : ℝ) + (A'.filter fun x => ¬ t₀ ≤ v x).card = A'.card := by
      exact_mod_cast A'.card_filter_add_card_filter_not (fun x => t₀ ≤ v x)
    linarith
  -- hence the mean is bounded below
  have hbar : Real.log t₀ - L ≤ gbar := by
    by_contra h
    have h3 := hdev T ((Finset.filter_subset _ _).trans hA') fun x hx => by
      have h4 : Real.log t₀ ≤ g x := by
        rw [hg]
        exact Real.log_le_log ht0 (Finset.mem_filter.1 hx).2
      exact pow_le_pow_left₀ hL0.le (by linarith) 2
    have := mul_pos hρ hN
    linarith
  -- and few sites of `A''` lie far below the mean
  set B := A''.filter fun x => g x < gbar - L with hB
  have hBcard : (B.card : ℝ) ≤ ρ * N / 4 := by
    refine hdev B ((Finset.filter_subset _ _).trans hA'') fun x hx => ?_
    have h3 := (Finset.mem_filter.1 hx).2
    have h4 : L ^ 2 ≤ (gbar - g x) ^ 2 := pow_le_pow_left₀ hL0.le (by linarith) 2
    linear_combination h4
  set G := A''.filter fun x => ¬ g x < gbar - L with hG
  have hGcard : ρ * N / 2 ≤ G.card := by
    have h8 : (B.card : ℝ) + G.card = A''.card := by
      exact_mod_cast A''.card_filter_add_card_filter_not (fun x => g x < gbar - L)
    have := mul_pos hρ hN
    linarith
  refine ⟨G, Finset.filter_subset _ _, hGcard, fun x hx => ?_⟩
  have h3 := not_lt.1 (Finset.mem_filter.1 hx).2
  have h4 : Real.log t₀ + -2 * L ≤ Real.log (v x) := by
    rw [← hg]
    linarith
  have h5 := Real.exp_le_exp.2 h4
  rwa [Real.exp_add, Real.exp_log ht0, Real.exp_log (hv x)] at h5

/-- proof of Lemma 9.13: `∑_{A''} w ≥ c₁k³`, with `c₁` depending only on `ρ`, the lower bound `κ` of `I = Im msc` and
the Poincaré
constant `CP`. -/
lemma sum_potential_ge {ρ κ CP : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hCP : 0 < CP) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (cd : Cond), (∀ x j, 0 ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
      ∀ (lo hi : Fin 3 → ℤ) (k : ℕ), 1 ≤ k → (∀ j, boxSide lo hi j ≤ 2 * (k : ℤ)) →
      ∀ I : ℝ, κ ≤ I → ∀ R A' A'' : Finset Λ, (∀ x : Λ, x ∈ R → x.1 ∈ box lo hi) → A' ⊆ R → A'' ⊆ R →
      (∀ g : Λ → ℝ, ∃ gbar : ℝ, ∑ x ∈ R, (g x - gbar) ^ 2 ≤
        CP * (2 * (k : ℝ)) ^ 2 * ∑ x ∈ R, ∑ y ∈ R, walkMatrix cd Λ x y * (g x - g y) ^ 2) →
      ∀ w : Λ → ℝ, (∀ x, 0 ≤ w x) →
      (∀ x, w x / I + (k : ℝ) ^ 2 * ∑ y, walkMatrix cd Λ x y * (w x - w y) = if x ∈ A' then 1 else 0) →
      ρ * (k : ℝ) ^ 3 ≤ A'.card → ρ * (k : ℝ) ^ 3 ≤ A''.card → c₁ * (k : ℝ) ^ 3 ≤ ∑ x ∈ A'', w x := by
  set C₁ := 64 / κ + 64 with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  set C₂ := 8 * CP * C₁ with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  set t₁ := ρ / (2 * C₁) * Real.exp (-2 * √(4 * C₂ / ρ)) with ht₁def
  have ht₁ : 0 < t₁ := by positivity
  refine ⟨ρ * t₁ / 4, by positivity, ?_⟩
  intro Λ cd hc hdeg lo hi k hk hside I hI R A' A'' hR hA' hA'' hP w hw heq hcard' hcard''
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : 0 < t₁ / 2 := by positivity
  obtain ⟨e1, e2⟩ := energy_bounds hc hdeg lo hi hk hside hκ hI R A' hR hA' w hw heq hε
  set v : Λ → ℝ := fun x => w x + t₁ / 2 with hv
  have hv0 : ∀ x, 0 < v x := fun x => add_pos_of_nonneg_of_pos (hw x) hε
  obtain ⟨gbar, hgbar⟩ := hP fun x => Real.log (v x)
  have h2 : ∑ x ∈ R, (Real.log (v x) - gbar) ^ 2 ≤ C₂ * (k : ℝ) ^ 3 := by
    refine hgbar.trans ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq ?_)
    rw [hC₂def, ← hC₁def]
    ring
  obtain ⟨G, hG, hGcard, hGv⟩ := level_bound hA' hA'' v (fun x => Real.log (v x)) hv0 (fun _ => rfl) gbar hρ
    (pow_pos hk0 3) hC₁ hC₂ hcard' hcard'' e1 h2
  rw [← ht₁def] at hGv
  have h3 : (G.card : ℝ) * (t₁ / 2) ≤ ∑ x ∈ A'', w x := by
    refine card_mul_le_sum hG (fun x _ => hw x) fun x hx => ?_
    have := hGv x hx
    simp only [hv] at this
    linarith
  have h4 := mul_le_mul_of_nonneg_right hGcard hε.le
  linear_combination h3 + h4

end QD.GPairs
