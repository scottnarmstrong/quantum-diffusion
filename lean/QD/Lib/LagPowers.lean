module

public import QD.Defs.M13.Level
public import QD.Lib.BulkInterval
public import QD.Lib.SampleSum
public import QD.Lib.ResponseWeight

/-!
# Library: the lag lengths, (18.20) and the count of the sources (§18.5)
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace QD.Lib.LagPowers

/-- `J_{k+n} = J_k^{B^n}`. -/
lemma lengthJ_add (M : ℕ) (B : ℝ) (k n : ℕ) : lengthJ M B (k + n) = lengthJ M B k ^ (B ^ n) := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, pow_add, mul_assoc]

/-- **(18.20)** (§18.5), for `L ≥ 1`, `J = L^{B^{j₀}}` and `r ≥ J^{200}`. -/
lemma lag_powers {B σ β ν₀ ν₁ ν₂ L r : ℝ} {l j₀ : ℕ} (hB : 2 ≤ B) (hβ : BetaChoice B σ β) (hσ : M17Powers ν₁ ν₂ σ)
    (hν : ν₀ ≤ 1) (hj : lagCond B β l j₀) (hL : 1 ≤ L) (hr : (L ^ (B ^ j₀)) ^ (200 : ℝ) ≤ r) :
    L ^ ν₀ ≤ (L ^ (B ^ j₀)) ^ (σ / 10 ^ 5) ∧ L ^ ν₀ ≤ (L ^ (B ^ j₀)) ^ (ν₂ / 20) ∧
      shellConst L ^ (3 * ((l : ℝ) + 2) ^ 3) ≤ (L ^ (B ^ j₀)) ^ (β / (5 * 10 ^ 6)) ∧
      (L ^ (B ^ j₀)) ^ (β / (5 * 10 ^ 6)) ≤ r ^ (β / 10 ^ 9) := by
  obtain ⟨hβ0, -, hβσ⟩ := hβ
  obtain ⟨hσ0, -, -, hmin⟩ := hσ
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  set N : ℝ := B ^ j₀ with hN
  have hN0 : 0 < N := pow_pos (by linarith only [hB]) _
  set q : ℝ := 3 * ((l : ℝ) + 2) ^ 3 with hq
  have hq0 : 0 ≤ q := by positivity
  have hNβ : 10 ^ 5 * (1 + q) < β * N := by
    have h := hj
    unfold lagCond at h
    rw [Real.rpow_neg (by linarith only [hB]), Real.rpow_natCast, ← hN, ← hq, inv_mul_lt_iff₀ hN0] at h
    linarith only [h]
  have hNβ1 : 10 ^ 5 ≤ β * N := by linarith only [hNβ, hq0]
  have hNσ : 10 ^ 5 ≤ N * σ := by
    have h1 : N * (8000 * B * β) ≤ N * σ := mul_le_mul_of_nonneg_left hβσ hN0.le
    have h2 : β * N ≤ N * (8000 * B * β) := by
      have h3 : 0 ≤ (β * N) * (8000 * B - 1) := mul_nonneg (mul_nonneg hβ0.le hN0.le) (by linarith only [hB])
      linarith only [h3]
    linarith only [h1, h2, hNβ1]
  have hν₂ : 2020 * σ ≤ ν₂ := by
    have h := hmin.trans (min_le_right _ _)
    linarith only [h]
  have hpow : ∀ x : ℝ, (L ^ N) ^ x = L ^ (N * x) := fun x => (Real.rpow_mul hL0 N x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hν, hNσ])
  · rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    have h := mul_le_mul_of_nonneg_left hν₂ hN0.le
    linarith only [hν, hNσ, h]
  · rw [hpow, shellConst, ← Real.rpow_mul hL0]
    refine Real.rpow_le_rpow_of_exponent_le hL ?_
    linarith only [hNβ, hq0]
  · have e : (L ^ N) ^ (β / (5 * 10 ^ 6)) = ((L ^ N) ^ (200 : ℝ)) ^ (β / 10 ^ 9) := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hL0 _)]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hL0 _) _) hr (div_nonneg hβ0.le (by norm_num))

/-- The lengths tend to infinity along the levels. -/
lemma tendsto_lengthJ {M : ℕ} (hM : 1 ≤ M) {B : ℝ} (hB : 1 < B) (k : ℕ) :
    Tendsto (fun i => lengthJ M B (k + i)) atTop atTop := by
  simp only [QD.Lib.BulkInterval.lengthJ_eq_exp]
  refine Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (by exact_mod_cast hM) _) ?_)
  exact (tendsto_pow_atTop_atTop_of_one_lt hB).comp (tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id)

/-- The sites of norm at most `R`, with their number. -/
lemma exists_sites {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Site, (∀ x : Site, Site.norm x ≤ R → x ∈ S) ∧ (S.card : ℝ) ≤ (2 * R + 1) ^ 3 := by
  set N : ℤ := ⌈R⌉ with hN
  refine ⟨(Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N).filter fun x => Site.norm x ≤ R, fun x hx => ?_,
    QD.Lib.SampleSum.card_filter_norm_le _ hR⟩
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hx⟩
  have h : |(x i : ℝ)| ≤ (N : ℝ) := (QD.Lib.ResponseWeight.abs_coord_le_norm x i).trans (hx.trans (Int.le_ceil R))
  rw [Finset.mem_Icc]
  exact abs_le.1 (by exact_mod_cast h)

/-- **The count** (§18.5): `Cr³` sources, each failing with probability at most `CL^{-D_1} ≤ Cr^{-6}`. -/
lemma count_le {n r L E Cs CD S : ℝ} (hr : 1 ≤ r) (hL : 0 < L) (hE : r ≤ L ^ E) (hCs : 0 < Cs) (hCD : 0 ≤ CD)
    (hS : S ≤ (2 * (Cs * r) + 1) ^ 3) (hn : n = 6 * E) :
    S * (CD * (2 * L ^ (-n))) ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (-3 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h6 : L ^ (-n) ≤ r ^ (-6 : ℝ) := by
    have e : L ^ (-n) = (L ^ E) ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul hL.le, hn]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hr0 hE (by norm_num)
  have hS' : S ≤ (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
    refine hS.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith only [hr]
  have h3 : r ^ (3 : ℝ) * r ^ (-6 : ℝ) = r ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hr0]
    norm_num
  have hY : 0 ≤ CD * (2 * L ^ (-n)) := mul_nonneg hCD (mul_nonneg zero_le_two (Real.rpow_nonneg hL.le _))
  refine (mul_le_mul_of_nonneg_right hS' hY).trans ?_
  have h := mul_le_mul_of_nonneg_left h6 (show 0 ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) by
    have := Real.rpow_nonneg hr0.le 3
    positivity)
  calc (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * (CD * (2 * L ^ (-n)))
      = CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * L ^ (-n) := by ring
    _ ≤ CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (3 : ℝ) * r ^ (-6 : ℝ) := h
    _ = CD * 2 * (2 * Cs + 1) ^ 3 * r ^ (-3 : ℝ) := by rw [mul_assoc, h3]

end QD.Lib.LagPowers
