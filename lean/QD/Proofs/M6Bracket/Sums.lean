module

public import QD.Defs.M6.Profiles
public import QD.Lib.Shells
public import QD.Lib.SupDist
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The two scalar sums of the near interval of Lemma 10.8

The geometric series on either side of the dividing shell, and the sum of `(1 + |x-a|)⁻¹` over a ball about another site.
-/

public section

open Finset

namespace QD.M6Bracket

/-- The two geometric series on either side of the dividing value `4ᵏ ≈ β/α`. -/
lemma sum_min_two_pow_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (K : ℕ) :
    ∑ k ∈ range K, min (α * 2 ^ k) (β / 2 ^ k) ≤ 4 * √(α * β) := by
  rcases hα.eq_or_lt with h | hα0
  · subst h
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    refine sum_nonpos fun k _ => ?_
    rw [zero_mul]
    exact min_le_left _ _
  have hex : ∃ k : ℕ, β ≤ α * 4 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (β / α) (by norm_num : (1 : ℝ) < 4)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hα0, mul_comm] at hk
    exact hk.le
  set k₀ := Nat.find hex with hk₀
  have hk : β ≤ α * 4 ^ k₀ := Nat.find_spec hex
  have h4 : ∀ k : ℕ, (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := fun k => by
    rw [← mul_pow]
    norm_num
  have hsq : √(α * β) * √(α * β) = α * β := Real.mul_self_sqrt (mul_nonneg hα hβ)
  have hs0 : 0 ≤ √(α * β) := Real.sqrt_nonneg _
  have h1 : ∑ k ∈ range k₀, min (α * 2 ^ k) (β / 2 ^ k) ≤ 2 * √(α * β) := by
    have hgeo : ∀ m : ℕ, ∑ k ∈ range m, (2 : ℝ) ^ k ≤ 2 ^ m := fun m => by
      have h := geom_sum_mul (2 : ℝ) m
      linarith
    refine (sum_le_sum fun k _ => min_le_left _ _).trans ?_
    rw [← mul_sum]
    rcases Nat.eq_zero_or_pos k₀ with h0 | h0
    · rw [h0, range_zero, sum_empty, mul_zero]
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hlt : α * 4 ^ m < β := not_le.1 (Nat.find_min hex (by omega : m < Nat.find hex))
    refine (mul_le_mul_of_nonneg_left (hgeo k₀) hα).trans ?_
    have h2 : α * 2 ^ m ≤ √(α * β) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h := mul_le_mul_of_nonneg_left hlt.le hα
      rw [h4] at h
      linear_combination h
    rw [hm, pow_succ]
    linear_combination 2 * h2
  have h2 : ∑ j ∈ range K, min (α * 2 ^ (k₀ + j)) (β / 2 ^ (k₀ + j)) ≤ 2 * √(α * β) := by
    have h3 : β / 2 ^ k₀ ≤ √(α * β) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity), sq ((2 : ℝ) ^ k₀), ← h4]
      linear_combination mul_le_mul_of_nonneg_left hk hβ
    calc ∑ j ∈ range K, min (α * 2 ^ (k₀ + j)) (β / 2 ^ (k₀ + j))
        ≤ ∑ j ∈ range K, β / 2 ^ k₀ * (1 / 2) ^ j := by
          refine sum_le_sum fun j _ => (min_le_right _ _).trans_eq ?_
          rw [pow_add, div_pow, one_pow, div_mul_div_comm, mul_one]
      _ = β / 2 ^ k₀ * ∑ j ∈ range K, (1 / 2 : ℝ) ^ j := by rw [mul_sum]
      _ ≤ √(α * β) * 2 := mul_le_mul h3 (sum_geometric_two_le K) (sum_nonneg fun _ _ => by positivity) hs0
      _ = 2 * √(α * β) := mul_comm _ _
  calc ∑ k ∈ range K, min (α * 2 ^ k) (β / 2 ^ k)
      ≤ ∑ k ∈ range (k₀ + K), min (α * 2 ^ k) (β / 2 ^ k) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ =>
          le_min (mul_nonneg hα (by positivity)) (div_nonneg hβ (by positivity))
    _ ≤ 4 * √(α * β) := by
        rw [sum_range_add]
        linarith

/-- `∑_{|a-y| ≤ r} (1 + |x-a|)⁻¹ ≤ 247 (1 + r)²`: inside distance `2(1 + r)` of `x` by shells, the rest by the volume. -/
lemma sum_inv_supDist_le (x y : Fin 3 → ℤ) (r : ℕ) (T : Finset (Fin 3 → ℤ)) (hT : ∀ a ∈ T, supDist a y ≤ r) :
    ∑ a ∈ T, (1 + (supDist x a : ℝ))⁻¹ ≤ 247 * (1 + (r : ℝ)) ^ 2 := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [← sum_filter_add_sum_filter_not T fun a => supDist a x ≤ 2 * r + 2]
  have hnear : ∑ a ∈ T.filter (fun a => supDist a x ≤ 2 * r + 2), (1 + (supDist x a : ℝ))⁻¹ ≤
      243 * (1 + (r : ℝ)) ^ 2 := by
    set F : ℕ → ℝ := fun j => if j ≤ 2 * r + 2 then (1 + (j : ℝ))⁻¹ else 0 with hF
    have hF0 : ∀ j, 0 ≤ F j := fun j => by
      rw [hF]
      dsimp only
      split_ifs <;> positivity
    obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le (T.filter fun a => supDist a x ≤ 2 * r + 2) x F hF0
    have e : ∑ a ∈ T.filter (fun a => supDist a x ≤ 2 * r + 2), (1 + (supDist x a : ℝ))⁻¹ =
        ∑ a ∈ T.filter (fun a => supDist a x ≤ 2 * r + 2), F (supDist a x) := by
      refine sum_congr rfl fun a ha => ?_
      rw [hF]
      dsimp only
      rw [ite_eq_left (mem_filter.1 ha).2, QD.Lib.SupDist.supDist_comm]
    rw [e]
    refine hN.trans ?_
    have h1 : ∀ j ∈ range N, 27 * (1 + (j : ℝ)) ^ 2 * F j ≤
        if j ∈ range (2 * r + 3) then 27 * (3 * (1 + (r : ℝ))) else 0 := by
      intro j _
      rw [hF]
      dsimp only
      by_cases hj : j ≤ 2 * r + 2
      · rw [ite_eq_left hj, ite_eq_left (mem_range.2 (by omega))]
        have hj' : (j : ℝ) ≤ 2 * r + 2 := by exact_mod_cast hj
        have h0 : (1 + (j : ℝ)) ≠ 0 := by positivity
        have e2 : 27 * (1 + (j : ℝ)) ^ 2 * (1 + (j : ℝ))⁻¹ = 27 * (1 + (j : ℝ)) := by field_simp
        rw [e2]
        linarith
      · rw [ite_eq_right hj, mul_zero]
        split_ifs <;> positivity
    refine (sum_le_sum h1).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    have hc : (((range N ∩ range (2 * r + 3)).card : ℕ) : ℝ) ≤ 3 * (1 + (r : ℝ)) := by
      have h := card_le_card (inter_subset_right (s₁ := range N) (s₂ := range (2 * r + 3)))
      rw [card_range] at h
      have h' : (((range N ∩ range (2 * r + 3)).card : ℕ) : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    ring
  have hfar : ∑ a ∈ T.filter (fun a => ¬supDist a x ≤ 2 * r + 2), (1 + (supDist x a : ℝ))⁻¹ ≤
      4 * (1 + (r : ℝ)) ^ 2 := by
    have h1 : ∀ a ∈ T.filter (fun a => ¬supDist a x ≤ 2 * r + 2), (1 + (supDist x a : ℝ))⁻¹ ≤
        (2 * (1 + (r : ℝ)))⁻¹ := by
      intro a ha
      have h := not_le.1 (mem_filter.1 ha).2
      rw [QD.Lib.SupDist.supDist_comm] at h
      have h' : ((2 * r + 2 : ℕ) : ℝ) ≤ supDist x a := by exact_mod_cast h.le
      push_cast at h'
      exact inv_anti₀ (by positivity) (by linarith)
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    have hc : (T.filter fun a => ¬supDist a x ≤ 2 * r + 2).card ≤ (2 * r + 1) ^ 3 := by
      rw [← QD.Lib.Shells.card_box_radius y r]
      exact card_le_card fun a ha => (QD.Lib.Shells.mem_box_radius a y r).2 (hT a (mem_filter.1 ha).1)
    have hc' : (((T.filter fun a => ¬supDist a x ≤ 2 * r + 2).card : ℕ) : ℝ) ≤ (2 * (1 + (r : ℝ))) ^ 3 := by
      have h : (((T.filter fun a => ¬supDist a x ≤ 2 * r + 2).card : ℕ) : ℝ) ≤ (((2 * r + 1) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast hc
      push_cast at h
      exact h.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
    have h0 : 2 * (1 + (r : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  linarith

end QD.M6Bracket
