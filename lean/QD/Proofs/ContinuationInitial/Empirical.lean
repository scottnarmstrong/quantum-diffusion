module

public import QD.Defs.M4.Bounds
public import QD.Defs.Setting.Inputs
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 11.2: item (ii) gives (P1)

Enlarge the box by one lattice spacing within `Λ` and use Jensen's inequality for `S` and
its unit column sums.
-/

public section

open scoped Matrix
open QD.M3 QD.M4

namespace QD.ContinuationInitial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The sum over a set of `S f` is at most the sum of `f` over a set containing the neighbours. -/
lemma sum_walk_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsym : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (F F' : Finset Λ) (hF : ∀ x ∈ F, ∀ y, S x y ≠ 0 → y ∈ F') (f : Λ → ℝ)
    (hf : ∀ y, 0 ≤ f y) : ∑ x ∈ F, ∑ y, S x y * f y ≤ ∑ y ∈ F', f y := by
  have h1 : ∑ x ∈ F, ∑ y, S x y * f y = ∑ x ∈ F, ∑ y ∈ F', S x y * f y := by
    refine Finset.sum_congr rfl fun x hx => (Finset.sum_subset (Finset.subset_univ F') fun y _ hy => ?_).symm
    rw [not_imp_comm.1 (hF x hx y) hy, zero_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (hf y) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun x _ _ => hS0 x y).trans ?_
  simp_rw [hsym _ y]
  exact (hrow y).le

/-- An excess norm bound as a bound on the sum of the powers. -/
lemma sum_excess_le {Q : Finset (Fin 3 → ℤ)} (hQ : 0 < Q.card) {C μ : ℝ} {f : Λ → ℝ} (h : excessNorm Q C f ≤ μ) :
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), max (f x - C) 0 ^ Numbers.excessExp ≤
      Q.card * μ ^ Numbers.excessExp := by
  have hk : Numbers.excessExp ≠ 0 := by
    unfold Numbers.excessExp
    exact Nat.succ_ne_zero _
  unfold excessNorm boxMean at h
  set T := ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), max (f x - C) 0 ^ Numbers.excessExp with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_right _ _) _
  have hQr : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ
  have h0 : 0 ≤ T / Q.card := div_nonneg hT0 hQr.le
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h Numbers.excessExp
  rw [one_div, Real.rpow_inv_natCast_pow h0 hk, div_le_iff₀ hQr] at h1
  linarith

/-- The box `Q` enlarged by one lattice spacing within the cube. -/
lemma exists_enlarged {n : ℕ} (hΛ : IsCubeOfSide Λ n) {J : ℝ} {Q : Finset (Fin 3 → ℤ)} (hQ : Q ⊆ Λ)
    (hbox : IsBoxWithSidesAtLeast J Q) :
    ∃ Q' : Finset (Fin 3 → ℤ), Q' ⊆ Λ ∧ IsBoxWithSidesAtLeast J Q' ∧ 0 < Q.card ∧ Q'.card ≤ 27 * Q.card ∧
      ∀ x y : Λ, x.1 ∈ Q → supDist x.1 y.1 ≤ 1 → y.1 ∈ Q' := by
  obtain ⟨a, rfl⟩ := hΛ
  obtain ⟨lo, hi, hlohi, rfl, hsides⟩ := hbox
  have hlo := Finset.mem_Icc.1 (hQ (Finset.mem_Icc.2 ⟨le_refl lo, hlohi⟩))
  have hhi := Finset.mem_Icc.1 (hQ (Finset.mem_Icc.2 ⟨hlohi, le_refl hi⟩))
  set lo' : Fin 3 → ℤ := fun i => max (lo i - 1) (a i + 1) with hlo'
  set hi' : Fin 3 → ℤ := fun i => min (hi i + 1) (a i + n) with hhi'
  have hlh : ∀ i : Fin 3, lo i ≤ hi i := fun i => hlohi i
  have h1 : lo' ≤ lo := fun i => by
    have h3 : a i + 1 ≤ lo i := hlo.1 i
    change max (lo i - 1) (a i + 1) ≤ lo i
    omega
  have h2 : hi ≤ hi' := fun i => by
    have h3 : hi i ≤ a i + n := hhi.2 i
    change hi i ≤ min (hi i + 1) (a i + n)
    omega
  have hside : ∀ i, 1 ≤ boxSide lo hi i := fun i => by
    have := hlh i
    unfold boxSide
    omega
  have hcard : ∀ u v : Fin 3 → ℤ, (box u v).card = ∏ i, (v i + 1 - u i).toNat := fun u v => by
    unfold box
    rw [Pi.card_Icc]
    exact Finset.prod_congr rfl fun i _ => Int.card_Icc _ _
  refine ⟨box lo' hi', fun w hw => ?_, ⟨lo', hi', h1.trans (hlohi.trans h2), rfl, fun i => ?_⟩, ?_, ?_,
    fun x y hx hxy => ?_⟩
  · obtain ⟨hw1, hw2⟩ := Finset.mem_Icc.1 hw
    exact Finset.mem_Icc.2 ⟨fun i => le_trans (le_max_right _ _) (hw1 i), fun i => le_trans (hw2 i) (min_le_right _ _)⟩
  · refine (hsides i).trans (Int.cast_le.2 ?_)
    have h3 : lo' i ≤ lo i := h1 i
    have h4 : hi i ≤ hi' i := h2 i
    unfold boxSide
    omega
  · exact Finset.card_pos.2 ⟨lo, Finset.mem_Icc.2 ⟨le_refl lo, hlohi⟩⟩
  · rw [hcard, hcard, show (27 : ℕ) = ∏ _i : Fin 3, 3 by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    have h3 := hlh i
    change (min (hi i + 1) (a i + n) + 1 - max (lo i - 1) (a i + 1)).toNat ≤ 3 * (hi i + 1 - lo i).toNat
    have h4 : a i + 1 ≤ lo i := hlo.1 i
    have h5 : hi i ≤ a i + n := hhi.2 i
    omega
  · have hx' := Finset.mem_Icc.1 hx
    have hy := Finset.mem_Icc.1 y.2
    have hd : ∀ i, (x.1 i - y.1 i).natAbs ≤ 1 := fun i => (Finset.sup_le_iff.1 hxy) i (Finset.mem_univ i)
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · have h3 : (x.1 i - y.1 i).natAbs ≤ 1 := hd i
      have h4 : lo i ≤ x.1 i := hx'.1 i
      have h5 : a i + 1 ≤ y.1 i := hy.1 i
      change max (lo i - 1) (a i + 1) ≤ y.1 i
      omega
    · have h3 : (x.1 i - y.1 i).natAbs ≤ 1 := hd i
      have h4 : x.1 i ≤ hi i := hx'.2 i
      have h5 : y.1 i ≤ a i + n := hy.2 i
      change y.1 i ≤ min (hi i + 1) (a i + n)
      omega

/-- The two empirical moments of `S Im g` on an arbitrary box, from the excesses on the enlarged box. -/
lemma moments_le {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsym : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (F F' : Finset Λ) (hF : ∀ x ∈ F, ∀ y, S x y ≠ 0 → y ∈ F') {N N' : ℝ}
    (hF' : (F'.card : ℝ) ≤ N') (hN : N' ≤ 27 * N) (v b : Λ → ℝ) (hv : ∀ y, 0 < v y) (hvb : ∀ y, v y ≤ b y)
    {k : ℕ} (hk : 2 ≤ k) {C μ Cw : ℝ} (hC : 0 < C) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hCw : 27 * 2 ^ (k - 1) * (C ^ k + 1) ≤ Cw) (hCCw : C ≤ Cw)
    (h₁ : ∑ x ∈ F', max ((v x)⁻¹ - C) 0 ^ k ≤ N' * μ ^ k) (h₂ : ∑ x ∈ F', max (b x - C) 0 ^ k ≤ N' * μ ^ k) :
    ∑ x ∈ F, ((S *ᵥ v) x)⁻¹ ^ k ≤ Cw * N ∧ ∑ x ∈ F, max ((S *ᵥ v) x - Cw) 0 ^ 2 ≤ (8 * μ) ^ 2 * N := by
  have hmv : ∀ x, (S *ᵥ v) x = ∑ y, S x y * v y := fun x => rfl
  have hN'0 : 0 ≤ N' := (Nat.cast_nonneg _).trans hF'
  have hN0 : 0 ≤ N := by linarith
  constructor
  · have hJ : ∀ x, ((S *ᵥ v) x)⁻¹ ^ k ≤ ∑ y, S x y * (v y)⁻¹ ^ k := fun x => by
      have h := (convexOn_zpow (-(k : ℤ))).map_sum_le (t := Finset.univ) (w := fun y => S x y) (p := v)
        (fun y _ => hS0 x y) (hrow x) (fun y _ => hv y)
      simp only [smul_eq_mul, zpow_neg, zpow_natCast, ← inv_pow] at h
      exact h
    refine (Finset.sum_le_sum fun x _ => hJ x).trans ?_
    refine (sum_walk_le hS0 hsym hrow F F' hF _ fun y => pow_nonneg (inv_nonneg.2 (hv y).le) k).trans ?_
    have h3 : ∀ y, (v y)⁻¹ ^ k ≤ 2 ^ (k - 1) * (C ^ k + max ((v y)⁻¹ - C) 0 ^ k) := fun y => by
      refine (pow_le_pow_left₀ (inv_nonneg.2 (hv y).le) ?_ k).trans (add_pow_le hC.le (le_max_right _ _) k)
      linarith [le_max_left ((v y)⁻¹ - C) 0]
    refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h4 : μ ^ k ≤ 1 := pow_le_one₀ hμ.le hμ1
    have h5 : (F'.card : ℝ) * C ^ k + ∑ x ∈ F', max ((v x)⁻¹ - C) 0 ^ k ≤ N' * (C ^ k + 1) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hF' (pow_nonneg hC.le k))
        (h₁.trans (mul_le_mul_of_nonneg_left h4 hN'0))
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h6 : 0 ≤ (2 : ℝ) ^ (k - 1) * (C ^ k + 1) := mul_nonneg (by positivity) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left hN h6
    have h8 := mul_le_mul_of_nonneg_right hCw hN0
    linear_combination h7 + h8
  · set e : Λ → ℝ := fun y => max (b y - C) 0 with he
    have he0 : ∀ y, 0 ≤ e y := fun y => le_max_right _ _
    have hJ : ∀ x, max ((S *ᵥ v) x - Cw) 0 ^ 2 ≤ ∑ y, S x y * e y ^ 2 := fun x => by
      have h1 : max ((S *ᵥ v) x - Cw) 0 ≤ ∑ y, S x y * e y := by
        refine max_le ?_ (Finset.sum_nonneg fun y _ => mul_nonneg (hS0 x y) (he0 y))
        have h2 : (S *ᵥ v) x - Cw = ∑ y, S x y * (v y - Cw) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow x, one_mul, hmv]
        rw [h2]
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hS0 x y)
        refine le_trans ?_ (le_max_left _ _)
        linarith [hvb y]
      have h3 : (∑ y, S x y * e y) ^ 2 ≤ (∑ y, S x y) * ∑ y, S x y * e y ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hS0 x y)
          (fun y _ => mul_nonneg (hS0 x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
      rw [hrow x, one_mul] at h3
      exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans h3
    refine (Finset.sum_le_sum fun x _ => hJ x).trans ?_
    refine (sum_walk_le hS0 hsym hrow F F' hF _ fun y => sq_nonneg (e y)).trans ?_
    have h4 : ∀ y, e y ^ 2 ≤ μ ^ 2 + μ ^ 2 * (e y ^ k / μ ^ k) := fun y => by
      rcases le_or_gt (e y) μ with h | h
      · exact (pow_le_pow_left₀ (he0 y) h 2).trans (le_add_of_nonneg_right
          (mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg (he0 y) _) (pow_nonneg hμ.le _))))
      · have h5 : (e y / μ) ^ 2 ≤ (e y / μ) ^ k := pow_le_pow_right₀ ((one_le_div hμ).2 h.le) hk
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg μ)
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hμ.ne'), div_pow] at h6
        linarith [sq_nonneg μ]
    refine (Finset.sum_le_sum fun y _ => h4 y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    have h7 : (∑ y ∈ F', e y ^ k) / μ ^ k ≤ N' := (div_le_iff₀ (pow_pos hμ k)).2 h₂
    have h8 : (F'.card : ℝ) * μ ^ 2 + μ ^ 2 * ((∑ y ∈ F', e y ^ k) / μ ^ k) ≤ N' * μ ^ 2 + μ ^ 2 * N' :=
      add_le_add (mul_le_mul_of_nonneg_right hF' (sq_nonneg _)) (mul_le_mul_of_nonneg_left h7 (sq_nonneg _))
    refine h8.trans ?_
    have h9 := mul_le_mul_of_nonneg_left hN (sq_nonneg μ)
    have h10 : 0 ≤ μ ^ 2 * N := mul_nonneg (sq_nonneg _) hN0
    linear_combination 2 * h9 + 10 * h10

/-- Item (ii) of Definition 10.2 gives the empirical bounds. -/
lemma empiricalBounds_of_excess {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hsym : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hrange : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1) {n : ℕ}
    (hcube : IsCubeOfSide Λ n) {J : ℝ} (hJn : J ≤ n) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ)
    (hg : ∀ x, 0 < (g x).im) (hle : ∀ x, (g x).im ≤ matOpNorm (block G x x)) {Cemp μ cw Cw : ℝ} (hC : 0 < Cemp)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμcw : 8 * μ ≤ cw) (hcw1 : cw ≤ 1)
    (hCw : 27 * 2 ^ (Numbers.excessExp - 1) * (Cemp ^ Numbers.excessExp + 1) ≤ Cw) (hCCw : Cemp ≤ Cw)
    (hCw1 : 1 ≤ Cw)
    (hex : ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q → ExcessesAtMost Cemp μ Q G g) : EmpiricalBounds Cw cw n J S g := by
  have hcw0 : 0 < cw := lt_of_lt_of_le (by positivity) hμcw
  refine ⟨hCw1, hcw0, hcw1, fun Q hQ hbox => ?_⟩
  rw [min_eq_right hJn] at hbox
  obtain ⟨Q', hQ', hbox', hQpos, hcard, hnbr⟩ := exists_enlarged hcube hQ hbox
  have hQ'pos : 0 < Q'.card := by
    obtain ⟨lo, hi, hlohi, rfl, -⟩ := hbox'
    exact Finset.card_pos.2 ⟨lo, Finset.mem_Icc.2 ⟨le_refl lo, hlohi⟩⟩
  obtain ⟨hex1, hex2⟩ := hex Q' hQ' hbox'
  have hk : 2 ≤ Numbers.excessExp := by
    unfold Numbers.excessExp
    exact Nat.le_add_left 2 998
  set F := Finset.univ.filter (fun x : Λ => x.1 ∈ Q) with hF
  set F' := Finset.univ.filter (fun x : Λ => x.1 ∈ Q') with hF'
  have hFF : ∀ x ∈ F, ∀ y, S x y ≠ 0 → y ∈ F' := fun x hx y hxy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hnbr x y (Finset.mem_filter.1 hx).2 (hrange x y hxy)⟩
  have hF'c : (F'.card : ℝ) ≤ Q'.card := Nat.cast_le.2 <|
    Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.1 hx).2) Subtype.val_injective.injOn
  have h := moments_le hS0 hsym hrow F F' hFF (N := Q.card) (N' := Q'.card) hF'c (by exact_mod_cast hcard)
    (fun y => (g y).im) (fun y => matOpNorm (block G y y)) hg hle hk hC hμ hμ1 hCw hCCw
    (sum_excess_le hQ'pos hex2) (sum_excess_le hQ'pos hex1)
  have hQr : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQpos
  constructor
  · change (∑ x ∈ F, ((S *ᵥ fun y => (g y).im) x)⁻¹ ^ 1000) / (Q.card : ℝ) ≤ Cw
    rw [div_le_iff₀ hQr]
    exact h.1
  · change √((∑ x ∈ F, max ((S *ᵥ fun y => (g y).im) x - Cw) 0 ^ 2) / (Q.card : ℝ)) ≤ cw
    rw [Real.sqrt_le_left hcw0.le, div_le_iff₀ hQr]
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) hμ.le) hμcw 2) hQr.le)

end QD.ContinuationInitial
