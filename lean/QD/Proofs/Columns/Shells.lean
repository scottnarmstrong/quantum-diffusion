module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.GeomSum

/-!
# Proposition 11.7: the weighted sum over all shells

From the growth `∑_{d < r} (W^16 + w^{-12}) ≤ K r^3` (`r ≥ h`), the fourth-power test
`∑ p² ≤ A h U²` and the three pure column tests `∑ w |Δ_i/h|^{2m} p ≤ B h² U` follows `∑ W (1 + d/h)^q p ≤ C h² U` for
`q ≤ m`. The paper's dyadic shells are used once, for the tail `∑ F (1 + d/h)^{-4}`; Hölder's inequality with the exponents
`3/4, 1/8, 1/8` is then applied on the whole region `d ≥ h`.
-/

public section

namespace QD.Columns

variable {ι : Type*} [Fintype ι]

/-- One point of the tail: `(1 + d/h)^{-4}` is at most the sum of `16^{1-j}` over the balls of radius `2^j h` containing it. -/
lemma inv_pow_four_le {d h : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (N : ℕ) (hN : d < 2 ^ N * h) :
    ((1 + d / h) ^ 4)⁻¹ ≤ ∑ j ∈ Finset.range (N + 1), if d < 2 ^ j * h then 16 * (1 / 16 : ℝ) ^ j else 0 := by
  classical
  have hex : ∃ j : ℕ, d < 2 ^ j * h := ⟨N, hN⟩
  set j := Nat.find hex with hj
  have hjs : d < 2 ^ j * h := Nat.find_spec hex
  have hjN : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' hex hN))
  have ht : 0 ≤ d / h := div_nonneg hd hh.le
  have hone : ((1 + d / h) ^ 4)⁻¹ ≤ 16 * (1 / 16 : ℝ) ^ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, pow_zero, mul_one]
      exact (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))).trans (by norm_num)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have hmin : ¬ d < 2 ^ k * h := Nat.find_min hex (by omega)
      have h2 : (2 : ℝ) ^ k ≤ 1 + d / h := by
        have : (2 : ℝ) ^ k ≤ d / h := by
          rw [le_div_iff₀ hh]
          exact not_lt.1 hmin
        linarith
      have h3 : (16 : ℝ) ^ k ≤ (1 + d / h) ^ 4 := by
        have h4 := pow_le_pow_left₀ (by positivity) h2 4
        rwa [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num] at h4
      refine (inv_anti₀ (by positivity) h3).trans_eq ?_
      rw [hk, pow_succ, one_div, inv_pow]
      ring
  refine hone.trans ?_
  have := Finset.single_le_sum (f := fun i => if d < 2 ^ i * h then 16 * (1 / 16 : ℝ) ^ i else 0)
    (fun i _ => by split <;> positivity) hjN
  simpa only [ite_eq_left hjs] using this

/-- The tail sum: a weight with `∑_{d < r} F ≤ K r^3` for `r ≥ h` has `∑ F (1 + d/h)^{-4} ≤ 32 K h^3`. -/
lemma tail_sum_le (d F : ι → ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hd : ∀ x, 0 ≤ d x) (hF : ∀ x, 0 ≤ F x)
    (hV : ∀ r, h ≤ r → ∑ x ∈ Finset.univ.filter (fun x => d x < r), F x ≤ K * r ^ 3) :
    ∑ x, F x * ((1 + d x / h) ^ 4)⁻¹ ≤ 32 * K * h ^ 3 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x, d x < 2 ^ N * h := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ x, d x) / h) (one_lt_two (α := ℝ))
    refine ⟨N, fun x => lt_of_le_of_lt (Finset.single_le_sum (fun y _ => hd y) (Finset.mem_univ x)) ?_⟩
    rwa [div_lt_iff₀ hh] at hN
  have h1 : ∑ x, F x * ((1 + d x / h) ^ 4)⁻¹ ≤
      ∑ j ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ j *
        ∑ x ∈ Finset.univ.filter (fun x => d x < 2 ^ j * h), F x := by
    refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (inv_pow_four_le hh (hd x) N (hN x)) (hF x)).trans_eq ?_
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  have h2 : ∀ j ∈ Finset.range (N + 1), 16 * (1 / 16 : ℝ) ^ j *
      ∑ x ∈ Finset.univ.filter (fun x => d x < 2 ^ j * h), F x ≤ 16 * K * h ^ 3 * (1 / 2 : ℝ) ^ j := fun j _ => by
    have hr : h ≤ 2 ^ j * h := le_mul_of_one_le_left hh.le (one_le_pow₀ one_le_two)
    refine (mul_le_mul_of_nonneg_left (hV _ hr) (by positivity)).trans_eq ?_
    have e : (1 / 16 : ℝ) ^ j * (2 ^ j) ^ 3 = (1 / 2) ^ j := by
      rw [← pow_mul, mul_comm j, pow_mul, ← mul_pow]
      norm_num
    rw [← e]
    ring
  refine h1.trans ((Finset.sum_le_sum h2).trans ?_)
  rw [← Finset.mul_sum]
  have h3 := sum_geometric_two_le (N + 1)
  have h4 : (0 : ℝ) ≤ 16 * K * h ^ 3 := by positivity
  exact (mul_le_mul_of_nonneg_left h3 h4).trans_eq (by ring)

/-- Hölder's inequality at one point, with the exponents `3/4, 1/8, 1/8`, in the form of the arithmetic mean. -/
lemma le_mean_of_pow_eight_le {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (h : x ^ 8 ≤ a ^ 6 * b * c) : x ≤ 3 / 4 * a + 1 / 8 * b + 1 / 8 * c := by
  have h1 := Real.geom_mean_le_arith_mean3_weighted (w₁ := 3 / 4) (w₂ := 1 / 8) (w₃ := 1 / 8) (p₁ := a) (p₂ := b)
    (p₃ := c) (by norm_num) (by norm_num) (by norm_num) ha hb hc (by norm_num)
  refine le_trans ?_ h1
  have e : ∀ (y w : ℝ) (n : ℕ), 0 ≤ y → (n : ℝ) = 8 * w → (y ^ w) ^ 8 = y ^ n := fun y w n hy hn => by
    rw [← Real.rpow_natCast (y ^ w), ← Real.rpow_mul hy, ← Real.rpow_natCast y n, hn, mul_comm]
    norm_num
  refine (pow_le_pow_iff_left₀ hx (by positivity) (by norm_num : (8 : ℕ) ≠ 0)).1 (h.trans_eq ?_)
  rw [mul_pow, mul_pow, e a (3 / 4) 6 ha (by norm_num), e b (1 / 8) 1 hb (by norm_num),
    e c (1 / 8) 1 hc (by norm_num), pow_one, pow_one]

/-- The region `d < h`: Cauchy--Schwarz with the fourth-power test. -/
lemma near_sum_le (s : Finset ι) (W p : ι → ℝ) {h U A K : ℝ} (hh : 0 < h) (hU : 0 ≤ U) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hW : ∀ x, 1 ≤ W x) (hWs : ∑ x ∈ s, W x ^ 16 ≤ K * h ^ 3) (h4 : ∑ x, p x ^ 2 ≤ A * h * U ^ 2) :
    ∑ x ∈ s, W x * p x ≤ A * K * h ^ 2 * U := by
  have h1 : ∑ x ∈ s, W x ^ 2 ≤ K * h ^ 3 :=
    (Finset.sum_le_sum fun x _ => pow_le_pow_right₀ (hW x) (by norm_num)).trans hWs
  have h2 : ∑ x ∈ s, p x ^ 2 ≤ A * h * U ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => sq_nonneg _).trans h4
  have h3 := (Finset.sum_mul_sq_le_sq_mul_sq s W p).trans
    (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h5 : (∑ x ∈ s, W x * p x) ^ 2 ≤ (A * K * h ^ 2 * U) ^ 2 := by
    refine h3.trans ?_
    have h6 : K * A ≤ (A * K) ^ 2 := by
      have h7 : 1 ≤ A * K := one_le_mul_of_one_le_of_one_le hA hK
      nlinarith
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ h ^ 4 * U ^ 2 by positivity)
    linear_combination h8
  exact (abs_le_of_sq_le_sq' h5 (by positivity)).2

/-- The region `d ≥ h`: Hölder's inequality with the column tests, the fourth-power test and the tail of `W^8 w^{-6}`. -/
lemma far_sum_le (d w W p : ι → ℝ) (Δ : Fin 3 → ι → ℝ) {h U A B K : ℝ} {m q : ℕ} (hh : 0 < h) (hU : 0 < U)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K) (hm : 1 ≤ m) (hq : q ≤ m) (hd : ∀ x, 0 ≤ d x) (hΔ : ∀ i x, 0 ≤ Δ i x)
    (hdΔ : ∀ x, ∃ i, d x = Δ i x) (hw : ∀ x, 0 < w x) (hW : ∀ x, 1 ≤ W x) (hp : ∀ x, 0 ≤ p x)
    (hV : ∀ r, h ≤ r → ∑ x ∈ Finset.univ.filter (fun x => d x < r), (W x ^ 16 + (w x)⁻¹ ^ 12) ≤ K * r ^ 3)
    (h4 : ∑ x, p x ^ 2 ≤ A * h * U ^ 2)
    (hc : ∀ i, ∑ x, w x * (Δ i x / h) ^ (2 * m) * p x ≤ B * h ^ 2 * U) :
    ∑ x ∈ Finset.univ.filter (fun x => ¬ d x < h), W x * (1 + d x / h) ^ q * p x ≤
      6 * B * A * K * 2 ^ m * h ^ 2 * U := by
  set s := Finset.univ.filter (fun x => ¬ d x < h) with hs
  set C := 6 * B * A * K * 2 ^ m with hC
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hC0 : 0 < C := by positivity
  have hw0 : ∀ x, 0 ≤ w x := fun x => (hw x).le
  have hW0 : ∀ x, 0 ≤ W x := fun x => zero_le_one.trans (hW x)
  set D₁ := 3 * B * h ^ 2 * U with hD₁
  set D₂ := A * h * U ^ 2 with hD₂
  set D₃ := 2 ^ (8 * m) * 256 * K * h ^ 3 with hD₃
  have hD₁0 : 0 < D₁ := by positivity
  have hD₂0 : 0 < D₂ := by positivity
  have hD₃0 : 0 < D₃ := by positivity
  set a : ι → ℝ := fun x => w x * (d x / h) ^ (2 * m) * p x with ha
  set c : ι → ℝ := fun x => W x ^ 8 * (w x)⁻¹ ^ 6 * (1 + d x / h) ^ (8 * q) * ((d x / h)⁻¹) ^ (12 * m) with hcdef
  have ht : ∀ x ∈ s, 1 ≤ d x / h := fun x hx => by
    rw [one_le_div hh]
    exact not_lt.1 (Finset.mem_filter.1 hx).2
  have ha0 : ∀ x, 0 ≤ a x := fun x =>
    mul_nonneg (mul_nonneg (hw0 x) (pow_nonneg (div_nonneg (hd x) hh.le) _)) (hp x)
  have hc0 : ∀ x, 0 ≤ c x := fun x => by
    have h1 := hW0 x
    have h2 := hw0 x
    have h3 : 0 ≤ d x / h := div_nonneg (hd x) hh.le
    positivity
  have hsa : ∑ x ∈ s, a x ≤ D₁ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => ha0 x).trans ?_
    have h1 : ∀ x, a x ≤ ∑ i, w x * (Δ i x / h) ^ (2 * m) * p x := fun x => by
      obtain ⟨i, hi⟩ := hdΔ x
      have h2 : a x = w x * (Δ i x / h) ^ (2 * m) * p x := by rw [ha, ← hi]
      rw [h2]
      exact Finset.single_le_sum (f := fun i => w x * (Δ i x / h) ^ (2 * m) * p x)
        (fun j _ => mul_nonneg (mul_nonneg (hw0 x) (pow_nonneg (div_nonneg (hΔ j x) hh.le) _)) (hp x))
        (Finset.mem_univ i)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => hc i).trans_eq ?_
    rw [Fin.sum_univ_three, hD₁]
    ring
  have hsb : ∑ x ∈ s, p x ^ 2 ≤ D₂ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ => sq_nonneg _).trans h4
  have hsc : ∑ x ∈ s, c x ≤ D₃ := by
    set F : ι → ℝ := fun x => W x ^ 16 + (w x)⁻¹ ^ 12 with hF
    have hF0 : ∀ x, 0 ≤ F x := fun x =>
      add_nonneg (pow_nonneg (hW0 x) _) (pow_nonneg (inv_nonneg.2 (hw0 x)) _)
    have h1 : ∀ x ∈ s, c x ≤ 2 ^ (8 * m) * 8 * (F x * ((1 + d x / h) ^ 4)⁻¹) := fun x hx => by
      have htx := ht x hx
      set t := d x / h with htdef
      have ht0 : 0 < t := lt_of_lt_of_le one_pos htx
      have e1 : (1 + t) ^ (8 * q) ≤ 2 ^ (8 * m) * t ^ (8 * m) := by
        rw [← mul_pow]
        exact (pow_le_pow_right₀ (by linarith) (by omega)).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
      have e2 : t ^ (8 * m) * t⁻¹ ^ (12 * m) ≤ 16 * ((1 + t) ^ 4)⁻¹ := by
        have e3 : t ^ (8 * m) * t⁻¹ ^ (12 * m) = t⁻¹ ^ (4 * m) := by
          rw [show 12 * m = 8 * m + 4 * m by ring, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow,
            one_mul]
        rw [e3]
        refine (pow_le_pow_of_le_one (inv_nonneg.2 ht0.le) (inv_le_one_of_one_le₀ htx)
          (show 4 ≤ 4 * m by omega)).trans ?_
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by positivity) (show 1 + t ≤ 2 * t by linarith) 4
        linear_combination this
      have e4 : W x ^ 8 * (w x)⁻¹ ^ 6 ≤ F x / 2 := by
        have := two_mul_le_add_sq (W x ^ 8) ((w x)⁻¹ ^ 6)
        rw [← pow_mul, ← pow_mul] at this
        simp only [hF]
        linarith
      have h5 : 0 ≤ W x ^ 8 * (w x)⁻¹ ^ 6 :=
        mul_nonneg (pow_nonneg (hW0 x) _) (pow_nonneg (inv_nonneg.2 (hw0 x)) _)
      calc c x = W x ^ 8 * (w x)⁻¹ ^ 6 * ((1 + t) ^ (8 * q) * t⁻¹ ^ (12 * m)) := by
              simp only [hcdef, ← htdef]
              ring
        _ ≤ F x / 2 * (2 ^ (8 * m) * (16 * ((1 + t) ^ 4)⁻¹)) := by
              refine mul_le_mul e4 ?_ (by positivity) (div_nonneg (hF0 x) zero_le_two)
              refine (mul_le_mul_of_nonneg_right e1 (by positivity)).trans ?_
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ x ∈ s, F x * ((1 + d x / h) ^ 4)⁻¹ ≤ 32 * K * h ^ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ =>
        mul_nonneg (hF0 x) (inv_nonneg.2 (pow_nonneg (add_nonneg zero_le_one (div_nonneg (hd x) hh.le)) _))).trans
        (tail_sum_le d F hh hK0.le hd hF0 hV)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [hD₃]
    ring
  have hpt : ∀ x ∈ s, W x * (1 + d x / h) ^ q * p x / (C * h ^ 2 * U) ≤
      3 / 4 * (a x / D₁) + 1 / 8 * (p x ^ 2 / D₂) + 1 / 8 * (c x / D₃) := fun x hx => by
    have htx := ht x hx
    have ht0 : 0 < d x / h := lt_of_lt_of_le one_pos htx
    have h1 := hW0 x
    have h2 := hp x
    refine le_mean_of_pow_eight_le (div_nonneg (ha0 x) hD₁0.le) (div_nonneg (sq_nonneg _) hD₂0.le)
      (div_nonneg (hc0 x) hD₃0.le) (div_nonneg (by positivity) (by positivity)) ?_
    set N := W x ^ 8 * (1 + d x / h) ^ (8 * q) * p x ^ 8 with hN
    have eL : (W x * (1 + d x / h) ^ q * p x / (C * h ^ 2 * U)) ^ 8 = N / (C ^ 8 * (h ^ 16 * U ^ 8)) := by
      rw [hN, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm q 8]
      ring
    have eR : (a x / D₁) ^ 6 * (p x ^ 2 / D₂) * (c x / D₃) =
        N / ((3 * B) ^ 6 * A * (2 ^ (8 * m) * 256 * K) * (h ^ 16 * U ^ 8)) := by
      have e1 : a x ^ 6 * p x ^ 2 * c x = N := by
        have e2 : ((d x / h) ^ (2 * m)) ^ 6 * ((d x / h)⁻¹) ^ (12 * m) = 1 := by
          rw [← pow_mul, show 2 * m * 6 = 12 * m by ring, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow]
        have e3 : w x ^ 6 * (w x)⁻¹ ^ 6 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (hw x).ne', one_pow]
        calc a x ^ 6 * p x ^ 2 * c x
            = (w x ^ 6 * (w x)⁻¹ ^ 6) * (((d x / h) ^ (2 * m)) ^ 6 * ((d x / h)⁻¹) ^ (12 * m)) * N := by
              simp only [ha, hcdef, hN]
              ring
          _ = N := by rw [e2, e3, one_mul, one_mul]
      rw [← e1, div_pow, div_mul_div_comm, div_mul_div_comm, hD₁, hD₂, hD₃]
      ring
    rw [eL, eR]
    have hN0 : 0 ≤ N := by positivity
    refine div_le_div_of_nonneg_left hN0 (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have e5 : C ^ 8 = 6 ^ 8 * B ^ 8 * A ^ 8 * K ^ 8 * 2 ^ (8 * m) := by
      rw [hC, mul_comm 8 m, pow_mul]
      ring
    have e6 : B ^ 6 ≤ B ^ 8 := pow_le_pow_right₀ hB (by norm_num)
    have e7 : A ≤ A ^ 8 := le_self_pow₀ hA (by norm_num)
    have e8 : K ≤ K ^ 8 := le_self_pow₀ hK (by norm_num)
    have e9 : B ^ 6 * A * K ≤ B ^ 8 * A ^ 8 * K ^ 8 :=
      mul_le_mul (mul_le_mul e6 e7 hA0.le (by positivity)) e8 hK0.le (by positivity)
    have e10 : (3 : ℝ) ^ 6 * 256 ≤ 6 ^ 8 := by norm_num
    have e11 := mul_le_mul_of_nonneg_right (mul_le_mul e10 e9 (by positivity) (by positivity))
      (show (0 : ℝ) ≤ 2 ^ (8 * m) by positivity)
    rw [e5]
    linear_combination e11
  have hsum : ∑ x ∈ s, W x * (1 + d x / h) ^ q * p x / (C * h ^ 2 * U) ≤ 1 := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    have r1 : (∑ x ∈ s, a x) / D₁ ≤ 1 := (div_le_one hD₁0).2 hsa
    have r2 : (∑ x ∈ s, p x ^ 2) / D₂ ≤ 1 := (div_le_one hD₂0).2 hsb
    have r3 : (∑ x ∈ s, c x) / D₃ ≤ 1 := (div_le_one hD₃0).2 hsc
    linarith
  rw [← Finset.sum_div, div_le_one (by positivity)] at hsum
  exact hsum

/-- **The weighted column sum** (proof of Proposition 11.7): the growth of `W^16 + w^{-12}`, the fourth-power test and the
three pure
column tests give `∑ W (1 + d/h)^q p ≤ 7 · 2^m A B K h² U` for every `q ≤ m`. -/
lemma weighted_sum_le (d w W p : ι → ℝ) (Δ : Fin 3 → ι → ℝ) {h U A B K : ℝ} {m q : ℕ} (hh : 0 < h) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hm : 1 ≤ m) (hq : q ≤ m) (hd : ∀ x, 0 ≤ d x) (hΔ : ∀ i x, 0 ≤ Δ i x)
    (hdΔ : ∀ x, ∃ i, d x = Δ i x) (hw : ∀ x, 0 < w x) (hW : ∀ x, 1 ≤ W x) (hp : ∀ x, 0 ≤ p x)
    (hV : ∀ r, h ≤ r → ∑ x ∈ Finset.univ.filter (fun x => d x < r), (W x ^ 16 + (w x)⁻¹ ^ 12) ≤ K * r ^ 3)
    (h4 : ∑ x, p x ^ 2 ≤ A * h * U ^ 2)
    (hc : ∀ i, ∑ x, w x * (Δ i x / h) ^ (2 * m) * p x ≤ B * h ^ 2 * U) :
    ∑ x, W x * (1 + d x / h) ^ q * p x ≤ 7 * 2 ^ m * A * B * K * h ^ 2 * U := by
  have hW0 : ∀ x, 0 ≤ W x := fun x => zero_le_one.trans (hW x)
  have hfac : ∀ x, 0 ≤ 1 + d x / h := fun x => add_nonneg zero_le_one (div_nonneg (hd x) hh.le)
  have hU : 0 ≤ U := by
    have h1 : 0 ≤ B * h ^ 2 * U := le_trans (Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (hw x).le (pow_nonneg (div_nonneg (hΔ 0 x) hh.le) _)) (hp x)) (hc 0)
    have h2 : 0 < B * h ^ 2 := mul_pos (lt_of_lt_of_le one_pos hB) (pow_pos hh 2)
    exact nonneg_of_mul_nonneg_right h1 h2
  rcases hU.eq_or_lt with hU0 | hU0
  · have h1 : ∑ x, p x ^ 2 = 0 := by
      refine le_antisymm (h4.trans_eq ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← hU0]
      ring
    have h2 : ∀ x, p x = 0 := fun x => pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 x (Finset.mem_univ x))
    rw [← hU0, mul_zero]
    simp [h2]
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hnear : ∑ x ∈ Finset.univ.filter (fun x => d x < h), W x * (1 + d x / h) ^ q * p x ≤
      2 ^ m * (A * K * h ^ 2 * U) := by
    have h1 : ∀ x ∈ Finset.univ.filter (fun x => d x < h),
        W x * (1 + d x / h) ^ q * p x ≤ 2 ^ m * (W x * p x) := fun x hx => by
      have hx1 : d x / h ≤ 1 := (div_le_one hh).2 (Finset.mem_filter.1 hx).2.le
      have h2 : (1 + d x / h) ^ q ≤ 2 ^ m :=
        (pow_le_pow_left₀ (hfac x) (by linarith) q).trans (pow_le_pow_right₀ one_le_two hq)
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hW0 x) (hp x))
      linear_combination h3
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (near_sum_le _ W p hh hU hA hK hW ?_ h4) (by positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hV h le_rfl)
    exact le_add_of_nonneg_right (pow_nonneg (inv_nonneg.2 (hw x).le) _)
  have hfar := far_sum_le d w W p Δ hh hU0 hA hB hK hm hq hd hΔ hdΔ hw hW hp hV h4 hc
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => d x < h)]
  refine (add_le_add hnear hfar).trans ?_
  have h1 : A * K ≤ A * B * K :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA0 hB) hK0
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ m * (h ^ 2 * U) by positivity)
  linear_combination h2

end QD.Columns
