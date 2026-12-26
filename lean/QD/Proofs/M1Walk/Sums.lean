module

public import QD.Defs.M1.Lattice
public import QD.Lib.Shells
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.SuccPred

/-!
# The elementary sums of Step 3 of Lemma 5.5
-/

public section

namespace QD.M1Walk

open Finset

/-- A geometric sum of exponentials starting at `k = 1`. -/
lemma sum_Ico_exp_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∑ k ∈ Ico 1 N, Real.exp (-(β * k)) ≤ 1 / β := by
  have hr1 : Real.exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h1 : Real.exp (-β) ≤ (1 + β)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp β])
  have h3 : ∀ M : ℕ, (∑ k ∈ Ico 1 (M + 1), Real.exp (-(β * k))) * (1 - Real.exp (-β)) =
      Real.exp (-β) * (1 - Real.exp (-β) ^ M) := by
    intro M
    have e : ∑ k ∈ Ico 1 (M + 1), Real.exp (-(β * k)) = Real.exp (-β) * ∑ j ∈ range M, Real.exp (-β) ^ j := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← pow_succ', ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e, mul_assoc, geom_sum_mul_neg]
  have h4 : (∑ k ∈ Ico 1 N, Real.exp (-(β * k))) * (1 - Real.exp (-β)) ≤ Real.exp (-β) := by
    cases N with
    | zero => simpa using (Real.exp_pos (-β)).le
    | succ M =>
      rw [h3 M]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
      linarith [pow_nonneg (Real.exp_pos (-β)).le M]
  set S := ∑ k ∈ Ico 1 N, Real.exp (-(β * k)) with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => (Real.exp_pos _).le
  set r := Real.exp (-β) with hr
  have h5 : r * (1 + β) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + β by linarith)
    rwa [inv_mul_cancel₀ (show 1 + β ≠ 0 by positivity)] at this
  rw [le_div_iff₀ hβ]
  nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + β by linarith),
    mul_le_mul_of_nonneg_left h5 hS0]

/-- The geometric sum of exponentials starting at `0`. -/
lemma sum_range_exp_le {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∑ k ∈ range N, Real.exp (-(β * k)) ≤ 1 + 1 / β := by
  have h1 : ∑ k ∈ range N, Real.exp (-(β * k)) ≤ ∑ k ∈ insert 0 (Ico 1 N), Real.exp (-(β * k)) := by
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => (Real.exp_pos _).le
    rw [mem_range] at hk
    rw [mem_insert, mem_Ico]
    omega
  refine h1.trans ?_
  rw [sum_insert (by simp)]
  have := sum_Ico_exp_le hβ N
  simpa using this

lemma inv_sqrt_cube_le (k : ℕ) (hk : 2 ≤ k) :
    (√(k : ℝ) ^ 3)⁻¹ ≤ 2 * ((√((k - 1 : ℕ) : ℝ))⁻¹ - (√(k : ℝ))⁻¹) := by
  set a := √((k - 1 : ℕ) : ℝ) with ha
  set b := √(k : ℝ) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k - 1 by omega))
  have hb0 : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hsq : b ^ 2 - a ^ 2 = 1 := by
    rw [ha, hb, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_sub (show 1 ≤ k by omega)]
    ring
  have h1 : 1 ≤ (b - a) * (2 * b) := by
    have : (b - a) * (b + a) = 1 := by linear_combination hsq
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e : 2 * (a⁻¹ - b⁻¹) = 2 * (b - a) / (a * b) := by
    field_simp
  rw [e, inv_eq_one_div, div_le_div_iff₀ (pow_pos hb0 3) (mul_pos ha0 hb0), one_mul]
  have h2 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb0.le
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  nlinarith

/-- The tail of `∑ k^{-3/2}`. -/
lemma sum_tail_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Ico (M + 1) (N + 1), (√(k : ℝ) ^ 3)⁻¹ ≤ 2 * (√(M : ℝ))⁻¹ := by
  have key : ∀ N, M ≤ N → ∑ k ∈ Ico (M + 1) (N + 1), (√(k : ℝ) ^ 3)⁻¹ ≤
      2 * ((√(M : ℝ))⁻¹ - (√(N : ℝ))⁻¹) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top (by omega)]
      have := inv_sqrt_cube_le (N + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      linarith
  have h0 : 0 ≤ (√(M : ℝ))⁻¹ := by positivity
  rcases le_total M N with h | h
  · have h1 : 0 ≤ (√(N : ℝ))⁻¹ := by positivity
    linarith [key N h]
  · rw [Ico_eq_empty (by omega), sum_empty]
    positivity

/-- `∑_{k ≥ 1} k^{-3/2} exp(-a R²/k) ≤ K / (1 + R)`. -/
lemma sum_heat_le (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ R N : ℕ,
      ∑ k ∈ Ico 1 N, (√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a * (R : ℝ) ^ 2 / k)) ≤ K / (1 + R) := by
  set K0 : ℝ := 1 + 32 / a ^ 2 with hK0
  have hK1 : 1 ≤ K0 := by
    have : 0 ≤ 32 / a ^ 2 := by positivity
    linarith
  refine ⟨K0 * 3, by positivity, fun R N => ?_⟩
  set M : ℕ := (1 + R) ^ 2 with hM
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hsM : √(M : ℝ) = 1 + R := by
    rw [hM]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hterm : ∀ k ∈ Ico 1 N, (√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a * (R : ℝ) ^ 2 / k)) ≤
      K0 * (√((max k M : ℕ) : ℝ) ^ 3)⁻¹ := by
    intro k hk
    rw [mem_Ico] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    have hexp : Real.exp (-(a * (R : ℝ) ^ 2 / k)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    rcases le_or_gt M k with h | h
    · rw [max_eq_left h]
      calc (√(k : ℝ) ^ 3)⁻¹ * Real.exp (-(a * (R : ℝ) ^ 2 / k)) ≤ (√(k : ℝ) ^ 3)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ K0 * (√(k : ℝ) ^ 3)⁻¹ := by
            rw [mul_one]
            exact le_mul_of_one_le_left (by positivity) hK1
    · rw [max_eq_right h.le, hsM]
      have hR : 1 ≤ R := by
        by_contra hc
        have : R = 0 := by omega
        rw [this] at hM
        omega
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      set r : ℝ := (R : ℝ) with hr
      set x : ℝ := r ^ 2 / k with hx
      have hx0 : 0 ≤ x := by positivity
      have hx4 : 1 / 4 ≤ x := by
        rw [hx, le_div_iff₀ hk0]
        have h1 : (k : ℝ) ≤ (1 + r) ^ 2 := by
          have : k ≤ (1 + R) ^ 2 := hM ▸ h.le
          rw [hr]
          exact_mod_cast this
        nlinarith
      set s : ℝ := √x with hs
      have hs2 : s ^ 2 = x := Real.sq_sqrt hx0
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hsh : 1 / 2 ≤ s := by nlinarith
      have hsx : s = r / √(k : ℝ) := by
        rw [hs, hx, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hax : a * r ^ 2 / k = a * x := by
        rw [hx]
        ring
      have he : Real.exp (-(a * x)) * x ^ 2 ≤ 2 / a ^ 2 := by
        have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a * x by positivity)
        have h2 : (a * x) ^ 2 / 2 ≤ Real.exp (a * x) := by
          have : 0 ≤ a * x := by positivity
          linarith
        rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        nlinarith
      have hmain : (√(k : ℝ) ^ 3)⁻¹ = s ^ 3 * (r ^ 3)⁻¹ := by
        have : 0 < r := by linarith
        rw [hsx]
        field_simp
      have h8 : (r ^ 3)⁻¹ ≤ 8 * ((1 + r) ^ 3)⁻¹ := by
        have h1 : (1 + r) ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        have hr0 : 0 < r := by linarith
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hs3 : s ^ 3 ≤ 2 * x ^ 2 := by
        rw [← hs2]
        have : 0 ≤ s ^ 3 := by positivity
        nlinarith
      have h9 : s ^ 3 * Real.exp (-(a * x)) ≤ 4 / a ^ 2 := by
        refine (mul_le_mul_of_nonneg_right hs3 (Real.exp_pos _).le).trans ?_
        have e : 4 / a ^ 2 = 2 * (2 / a ^ 2) := by ring
        rw [e]
        linarith
      rw [hmain, hax]
      have h10 : s ^ 3 * (r ^ 3)⁻¹ * Real.exp (-(a * x)) = (s ^ 3 * Real.exp (-(a * x))) * (r ^ 3)⁻¹ := by ring
      rw [h10]
      have hr0 : 0 < r := by linarith
      refine (mul_le_mul h9 h8 (by positivity) (by positivity)).trans ?_
      have e : 4 / a ^ 2 * (8 * ((1 + r) ^ 3)⁻¹) = 32 / a ^ 2 * ((1 + r) ^ 3)⁻¹ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Ico 1 N ⊆ Ico 1 (M + 1) ∪ Ico (M + 1) (N + 1) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mem_union, mem_Ico, mem_Ico]
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have hd : Disjoint (Ico 1 (M + 1)) (Ico (M + 1) (N + 1)) := Ico_disjoint_Ico_consecutive _ _ _
  rw [sum_union hd]
  have h1 : ∑ k ∈ Ico 1 (M + 1), (√((max k M : ℕ) : ℝ) ^ 3)⁻¹ = 1 / (1 + R) := by
    have : ∀ k ∈ Ico 1 (M + 1), (√((max k M : ℕ) : ℝ) ^ 3)⁻¹ = ((1 + (R : ℝ)) ^ 3)⁻¹ := by
      intro k hk
      rw [mem_Ico] at hk
      rw [max_eq_right (by omega), hsM]
    rw [sum_congr rfl this, sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, hM]
    push_cast
    field_simp
  have h2 : ∑ k ∈ Ico (M + 1) (N + 1), (√((max k M : ℕ) : ℝ) ^ 3)⁻¹ ≤ 2 * (1 / (1 + R)) := by
    have : ∀ k ∈ Ico (M + 1) (N + 1), (√((max k M : ℕ) : ℝ) ^ 3)⁻¹ = (√(k : ℝ) ^ 3)⁻¹ := by
      intro k hk
      rw [mem_Ico] at hk
      rw [max_eq_left (by omega)]
    rw [sum_congr rfl this, one_div, ← hsM]
    exact sum_tail_le M N hM1
  rw [h1, show (3 : ℝ) / (1 + R) = 1 / (1 + R) + 2 * (1 / (1 + R)) by ring]
  exact add_le_add le_rfl h2

/-! ### Exponentials against powers -/

lemma rpow_le_exp {c m t : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    t ^ m ≤ (2 * m / c) ^ m * Real.exp (c * t / 2) := by
  rcases hm.eq_or_lt with h | h
  · rw [← h, Real.rpow_zero, Real.rpow_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  set u : ℝ := t * c / (2 * m) with hu
  have hu0 : 0 ≤ u := by positivity
  have e : t = (2 * m / c) * u := by
    rw [hu]
    field_simp
  have h1 : u ^ m ≤ Real.exp (c * t / 2) := by
    have h2 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    refine (Real.rpow_le_rpow hu0 h2 hm).trans_eq ?_
    rw [← Real.exp_mul, hu]
    congr 1
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (show 0 ≤ 2 * m / c by positivity) m)
  rwa [← Real.mul_rpow (by positivity) hu0, ← e] at h3

/-- `∑_j (1 + j) exp(-c j / (2h)) ≤ (2 + 4/c)² h²` for `h ≥ 1/2`. -/
lemma sum_linear_exp_le {c h : ℝ} (hc : 0 < c) (hh : 1 / 2 ≤ h) (N : ℕ) :
    ∑ j ∈ range N, (1 + (j : ℝ)) * Real.exp (-(c * j / (2 * h))) ≤ (2 + 4 / c) ^ 2 * h ^ 2 := by
  have hh0 : 0 < h := by linarith
  set β : ℝ := c / (4 * h) with hβ
  have hβ0 : 0 < β := by positivity
  set L : ℝ := 1 + 1 / β with hL
  have hL0 : 0 ≤ L := by positivity
  have hLh : L ≤ (2 + 4 / c) * h := by
    have e : L = 1 + 4 / c * h := by
      rw [hL, hβ]
      field_simp
    rw [e]
    nlinarith
  have hterm : ∀ j ∈ range N, (1 + (j : ℝ)) * Real.exp (-(c * j / (2 * h))) ≤ L * Real.exp (-(β * j)) := by
    intro j _
    have h1 : 1 + (j : ℝ) ≤ L * (1 + β * j) := by
      have e : L * (1 + β * j) = 1 + j + 1 / β + β * j := by
        rw [hL]
        field_simp
        ring
      rw [e]
      have h2 : 0 ≤ 1 / β := by positivity
      have h3 : 0 ≤ β * j := by positivity
      linarith
    have h2 : 1 + (j : ℝ) ≤ L * Real.exp (β * j) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (β * j)]) hL0)
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hβ]
    field_simp
    ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_range_exp_le hβ0 N) hL0).trans ?_
  rw [← hL, ← mul_pow, sq]
  exact mul_le_mul hLh hLh hL0 (by positivity)

end QD.M1Walk
