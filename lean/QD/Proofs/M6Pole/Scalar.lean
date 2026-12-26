module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 10.10, Step 1: the scalar inequalities

For positive weights `r_j` (the `(λ - λ_j)⁻¹`):

* `sq_le_of_weighted`: if `ξ ∑ r³ = ∑ r³ x`, then `ξ² ∑ r³ ≤ ∑ r³ x²` ("convexity gives the bracket bound");
* `second_le`: for `c ≥ 0` symmetric, `∑_{j,k} (2r_j³r_k + r_j²r_k²) c_jk ≤ 3 ∑_j r_j³ ∑_k r_k c_jk` ((10.39), using
  `2r_j²r_k² ≤ r_j³r_k + r_jr_k³`);
* `power_mean`: if `∑ r² = n/a²` (`n` terms) then `n/a³ ≤ ∑ r³` ("`∑r²/∑r³ ≤ a` by the power mean inequality");
* `card_large_le`, `sum_large_le`: at most `∑ μ¹⁶/(a/2)¹⁶` of the `μ_k` exceed `a/2`, and the sum of the corresponding `r_k` is at
  most `X` when `X² ≥ #(large) ∑ r²` (Cauchy–Schwarz).
-/

@[expose] public section

namespace QD.M6Pole

variable {ι : Type*} [Fintype ι]

/-- Convexity: `ξ² ∑ r³ ≤ ∑ r³ x²` when `ξ ∑ r³ = ∑ r³ x`, `r ≥ 0`. -/
lemma sq_le_of_weighted {r x : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {ξ : ℝ} (h : ξ * ∑ j, r j ^ 3 = ∑ j, r j ^ 3 * x j) :
    ξ ^ 2 * ∑ j, r j ^ 3 ≤ ∑ j, r j ^ 3 * x j ^ 2 := by
  have h0 : 0 ≤ ∑ j, r j ^ 3 * (x j - ξ) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg (hr j) 3) (sq_nonneg _)
  have e : ∑ j, r j ^ 3 * (x j - ξ) ^ 2 =
      ∑ j, r j ^ 3 * x j ^ 2 - 2 * ξ * ∑ j, r j ^ 3 * x j + ξ ^ 2 * ∑ j, r j ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, ← h] at h0
  linarith

/-- Summed over a family: `∑_ι ξ_ι² ≤ v` if `∑_ι x_{ι j}² ≤ v` for every `j`. -/
lemma sum_sq_le_of_weighted {κ : Type*} [Fintype κ] {r : ι → ℝ} (hr : ∀ j, 0 < r j) [Nonempty ι]
    {x : κ → ι → ℝ} {ξ : κ → ℝ} (h : ∀ i, ξ i * ∑ j, r j ^ 3 = ∑ j, r j ^ 3 * x i j) {v : ℝ}
    (hv : ∀ j, ∑ i, x i j ^ 2 ≤ v) : ∑ i, ξ i ^ 2 ≤ v := by
  have hS : 0 < ∑ j, r j ^ 3 := Finset.sum_pos (fun j _ => pow_pos (hr j) 3) Finset.univ_nonempty
  have h1 : (∑ i, ξ i ^ 2) * ∑ j, r j ^ 3 ≤ v * ∑ j, r j ^ 3 := by
    calc (∑ i, ξ i ^ 2) * ∑ j, r j ^ 3 = ∑ i, ξ i ^ 2 * ∑ j, r j ^ 3 := Finset.sum_mul _ _ _
      _ ≤ ∑ i, ∑ j, r j ^ 3 * x i j ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_of_weighted (fun j => (hr j).le) (h i)
      _ = ∑ j, r j ^ 3 * ∑ i, x i j ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j, r j ^ 3 * v := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (pow_nonneg (hr j).le 3)
      _ = v * ∑ j, r j ^ 3 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact le_of_mul_le_mul_right h1 hS

/-- (10.39): `∑_{j,k} (2r_j³r_k + r_j²r_k²) c_jk ≤ 3 ∑_j r_j³ ∑_k r_k c_jk`. -/
lemma second_le {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {c : ι → ι → ℝ} (hc : ∀ j k, 0 ≤ c j k)
    (hsym : ∀ j k, c j k = c k j) :
    ∑ j, ∑ k, (2 * r j ^ 3 * r k + r j ^ 2 * r k ^ 2) * c j k ≤ 3 * ∑ j, r j ^ 3 * ∑ k, r k * c j k := by
  have hswap : ∑ j, ∑ k, r j * r k ^ 3 * c j k = ∑ j, ∑ k, r j ^ 3 * r k * c j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hsym]
    ring
  have hpt : ∀ j k, 2 * (r j ^ 2 * r k ^ 2 * c j k) ≤ r j ^ 3 * r k * c j k + r j * r k ^ 3 * c j k := by
    intro j k
    have h0 : 0 ≤ r j * r k * (r j - r k) ^ 2 * c j k :=
      mul_nonneg (mul_nonneg (mul_nonneg (hr j) (hr k)) (sq_nonneg _)) (hc j k)
    have e : r j ^ 3 * r k * c j k + r j * r k ^ 3 * c j k - 2 * (r j ^ 2 * r k ^ 2 * c j k) =
        r j * r k * (r j - r k) ^ 2 * c j k := by ring
    linarith
  have h2 : 2 * ∑ j, ∑ k, r j ^ 2 * r k ^ 2 * c j k ≤ 2 * ∑ j, ∑ k, r j ^ 3 * r k * c j k := by
    calc 2 * ∑ j, ∑ k, r j ^ 2 * r k ^ 2 * c j k = ∑ j, ∑ k, 2 * (r j ^ 2 * r k ^ 2 * c j k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j, ∑ k, (r j ^ 3 * r k * c j k + r j * r k ^ 3 * c j k) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpt j k
      _ = (∑ j, ∑ k, r j ^ 3 * r k * c j k) + ∑ j, ∑ k, r j * r k ^ 3 * c j k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
      _ = 2 * ∑ j, ∑ k, r j ^ 3 * r k * c j k := by rw [hswap]; ring
  have e1 : ∑ j, ∑ k, (2 * r j ^ 3 * r k + r j ^ 2 * r k ^ 2) * c j k =
      2 * ∑ j, ∑ k, r j ^ 3 * r k * c j k + ∑ j, ∑ k, r j ^ 2 * r k ^ 2 * c j k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have e2 : ∑ j, r j ^ 3 * ∑ k, r k * c j k = ∑ j, ∑ k, r j ^ 3 * r k * c j k := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e1, e2]
  linarith

/-- The power mean inequality: `∑ r² = n/a²` gives `n/a³ ≤ ∑ r³` (`n` the number of terms). -/
lemma power_mean {r : ι → ℝ} (hr : ∀ j, 0 ≤ r j) {a : ℝ} (ha : 0 < a)
    (h : ∑ j, r j ^ 2 = Fintype.card ι / a ^ 2) : Fintype.card ι / a ^ 3 ≤ ∑ j, r j ^ 3 := by
  have hpt : ∀ j, r j ^ 2 ≤ 2 * a / 3 * r j ^ 3 + 1 / (3 * a ^ 2) := by
    intro j
    have h0 : 0 ≤ (a * r j - 1) ^ 2 * (2 * (a * r j) + 1) :=
      mul_nonneg (sq_nonneg _) (by have := mul_nonneg ha.le (hr j); linarith)
    have e : 2 * a / 3 * r j ^ 3 + 1 / (3 * a ^ 2) - r j ^ 2 =
        (a * r j - 1) ^ 2 * (2 * (a * r j) + 1) / (3 * a ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (a * r j - 1) ^ 2 * (2 * (a * r j) + 1) / (3 * a ^ 2) := by positivity
    linarith
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h] at hs
  set N : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have e1 : N / a ^ 3 = (3 / (2 * a)) * (N / a ^ 2 - N * (1 / (3 * a ^ 2))) := by
    field_simp
    ring
  have e2 : ∑ j, r j ^ 3 = (3 / (2 * a)) * (2 * a / 3 * ∑ j, r j ^ 3) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open Finset in
/-- At most `∑ μ¹⁶/t¹⁶` of the `μ_k` exceed `t > 0`. -/
lemma card_large_le (μ : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun k => t < μ k).card : ℝ) * t ^ 16 ≤ ∑ k, μ k ^ 16 := by
  have h1 := Finset.card_nsmul_le_sum (univ.filter fun k => t < μ k) (fun k => μ k ^ 16) (t ^ 16)
    (fun k hk => pow_le_pow_left₀ ht.le (Finset.mem_filter.1 hk).2.le 16)
  rw [nsmul_eq_mul] at h1
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_)
  exact Even.pow_nonneg (by decide) _

open Finset in
/-- Cauchy–Schwarz over the large ones: `∑_{large} r ≤ X` if `#(large) ∑ r² ≤ X²`. -/
lemma sum_large_le {r μ : ι → ℝ} (hr : ∀ k, 0 ≤ r k) (t : ℝ) {X : ℝ} (hX : 0 ≤ X)
    (h : ((univ.filter fun k => t < μ k).card : ℝ) * ∑ k, r k ^ 2 ≤ X ^ 2) :
    ∑ k ∈ univ.filter (fun k => t < μ k), r k ≤ X := by
  set s := univ.filter fun k => t < μ k
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) r
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ k ∈ s, r k ^ 2 ≤ ∑ k, r k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => sq_nonneg _
  have h2 : (∑ k ∈ s, r k) ^ 2 ≤ X ^ 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)).trans h)
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => hr k) hX two_ne_zero).1 h2

open Finset in
/-- The row bound: the small `μ_k` (where `r_k ≤ b`) against the row sum, the large ones against the entry bound. -/
lemma row_le {r c μ : ι → ℝ} {t b e ρ : ℝ} (hr : ∀ k, 0 ≤ r k) (hc : ∀ k, 0 ≤ c k) (hb : 0 ≤ b)
    (hlow : ∀ k, μ k ≤ t → r k ≤ b) (hce : ∀ k, c k ≤ e) (hρ : ∑ k, c k ≤ ρ) :
    ∑ k, r k * c k ≤ b * ρ + e * ∑ k ∈ univ.filter (fun k => t < μ k), r k := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun k => t < μ k)]
  have h1 : ∑ k ∈ univ.filter (fun k => t < μ k), r k * c k ≤ e * ∑ k ∈ univ.filter (fun k => t < μ k), r k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left (hce k) (hr k)
  have h2 : ∑ k ∈ univ.filter (fun k => ¬ t < μ k), r k * c k ≤ b * ρ := by
    calc ∑ k ∈ univ.filter (fun k => ¬ t < μ k), r k * c k
        ≤ ∑ k ∈ univ.filter (fun k => ¬ t < μ k), b * c k := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_right (hlow k (not_lt.1 (Finset.mem_filter.1 hk).2)) (hc k)
      _ ≤ ∑ k, b * c k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => mul_nonneg hb (hc k)
      _ = b * ∑ k, c k := (Finset.mul_sum _ _ _).symm
      _ ≤ b * ρ := mul_le_mul_of_nonneg_left hρ hb
  linarith

end QD.M6Pole
