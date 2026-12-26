module

public import QD.Defs.M9.Parameters
public import QD.Defs.Setting.Lengths
public import QD.Lib.LengthLarge
public import QD.Lib.RpowEventually
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.BulkInterval
public import QD.Lib.M9CellsShared
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# "For large `M`": the numerical facts used by the event

§14.15, with Lemma 14.2 (`1 + ⌈3log₂(n+1)⌉R² < J^{0.001}`, `R = J^{ν₀/2}`) and the
error bounds (3.3): for all large `M` and every level `j`, with `J = J_j`,
* `J ≥ J₀`, `J > 1`, the bound of Lemma 14.2 for every `n ≤ J^{B³}`, and `J^{ν₀/2} < J^{0.001}`;
* `M^{-0.43} ≤ c₀`, `𝖺_j ≤ c₀/2`, the bulk enlargement at most `(2 - A₀)/4`;
* `|C|J^{-0.1}, |C|J^{-0.0001} ≤ c₀/4` and `|C|J^{-0.1}, |C|J^{-0.2} < M^{-0.46}/2`.
-/

@[expose] public section

open Filter Topology

namespace QD.M9EventClaim

/-- The bound of Lemma 14.2 at a large length: `1 + ⌈3log₂(n+1)⌉ J^{ν} < J^{0.001}` for every `n ≤ J^{K}`. -/
lemma eventually_endnorm_bound {K ν : ℝ} (hν : ν ≤ 1 / 10000) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ J ^ K →
      1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ (ν / 2)) ^ 2 < J ^ (0.001 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 1,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (3 * |K| / Real.log 2) (by norm_num : (0 : ℝ) < 1 / 10000),
    QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow 6 (by norm_num : (2 / 10000 : ℝ) < 0.001) one_pos]
    with J hJ1 hlog hlt n hn
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hR : (J ^ (ν / 2)) ^ 2 = J ^ ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have hRle : J ^ ν ≤ J ^ (1 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hν
  have hR0 : 0 ≤ J ^ ν := Real.rpow_nonneg hJ0.le _
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg hJ1
  -- `log₂(n + 1) ≤ 1 + |K| log J / log 2`
  have hJK : 1 ≤ J ^ |K| := Real.one_le_rpow hJ1 (abs_nonneg K)
  have hnK : (n : ℝ) ≤ J ^ |K| := hn.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (le_abs_self K))
  have hlb : Real.logb 2 ((n : ℝ) + 1) ≤ 1 + |K| * Real.log J / Real.log 2 := by
    have h1 : Real.logb 2 ((n : ℝ) + 1) ≤ Real.logb 2 (2 * J ^ |K|) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at h1
    have h2 : Real.logb 2 (J ^ |K|) = |K| * Real.log J / Real.log 2 := by rw [Real.logb, Real.log_rpow hJ0]
    linarith
  have hceil : (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) ≤ 4 + J ^ (1 / 10000 : ℝ) := by
    have h1 := (Int.ceil_lt_add_one (3 * Real.logb 2 ((n : ℝ) + 1))).le
    have h2 : 3 * (|K| * Real.log J / Real.log 2) = 3 * |K| / Real.log 2 * Real.log J := by ring
    linarith
  have hc0 : 0 ≤ 4 + J ^ (1 / 10000 : ℝ) := by positivity
  have e2 : J ^ (1 / 10000 : ℝ) * J ^ (1 / 10000 : ℝ) = J ^ (2 / 10000 : ℝ) := by
    rw [← Real.rpow_add hJ0]
    norm_num
  have h1le : 1 ≤ J ^ (2 / 10000 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
  have h12 : J ^ (1 / 10000 : ℝ) ≤ J ^ (2 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  rw [hR]
  calc 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * J ^ ν
      ≤ 1 + (4 + J ^ (1 / 10000 : ℝ)) * J ^ (1 / 10000 : ℝ) := by
        have := mul_le_mul hceil hRle hR0 hc0
        linarith
    _ ≤ 6 * J ^ (2 / 10000 : ℝ) := by nlinarith
    _ < 1 * J ^ (0.001 : ℝ) := hlt
    _ = J ^ (0.001 : ℝ) := one_mul _

/-- **The numerical facts for large `M`.** -/
lemma eventually_large {p : M9.Params} (hp : p.Admissible) (hq : ∃ k : ℕ, p.qStar = k) {A₀ Cbulk c₀ J₀ C Ca : ℝ}
    (hc₀ : 0 < c₀) (hCbulk : 0 ≤ Cbulk) (hA₀ : A₀ < 2) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ (M : ℝ) ^ (-Numbers.sameSignExp) ≤ c₀ ∧ (∀ j, errorBoundA M p.B Ca j ≤ c₀ / 2) ∧
      (∀ j, bulkEnlargement M p.B Cbulk j ≤ (2 - A₀) / 4) ∧
      ∀ j, J₀ ≤ lengthJ M p.B j ∧ 1 < lengthJ M p.B j ∧
        (∀ n : ℕ, (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
          1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (lengthJ M p.B j ^ (p.ν₀ / 2)) ^ 2 <
            lengthJ M p.B j ^ (0.001 : ℝ)) ∧
        lengthJ M p.B j ^ (p.ν₀ / 2) < lengthJ M p.B j ^ (0.001 : ℝ) ∧
        |C| * lengthJ M p.B j ^ (-0.1 : ℝ) ≤ c₀ / 4 ∧ |C| * lengthJ M p.B j ^ (-0.0001 : ℝ) ≤ c₀ / 4 ∧
        |C| * lengthJ M p.B j ^ (-0.1 : ℝ) < (M : ℝ) ^ (-Numbers.initialErrorExp) / 2 ∧
        |C| * lengthJ M p.B j ^ (-0.2 : ℝ) < (M : ℝ) ^ (-Numbers.initialErrorExp) / 2 := by
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hq).2.2.2.1
  have hB1 : 1 ≤ p.B := le_trans one_le_two hB
  obtain ⟨hν0, hν16, -⟩ := hp
  have hν : p.ν₀ ≤ 1 / 10000 := hν16.trans (by norm_num)
  have hr : Tendsto (fun J : ℝ => J ^ (-2 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop two_pos
  have hbulk : ∀ᶠ J : ℝ in atTop, J ^ (-2 : ℝ) ≤ 1 / 2 ∧ Cbulk * (2 * J ^ (-2 : ℝ)) ≤ (2 - A₀) / 4 := by
    have h := (hr.const_mul 2).const_mul Cbulk
    rw [mul_zero, mul_zero] at h
    exact (hr.eventually (eventually_le_nhds (by norm_num))).and (h.eventually (eventually_le_nhds (by linarith)))
  have hJev : ∀ᶠ J : ℝ in atTop, J₀ ≤ J ∧ 1 < J ∧
      (∀ n : ℕ, (n : ℝ) ≤ J ^ (p.B ^ 3) →
        1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (J ^ (p.ν₀ / 2)) ^ 2 < J ^ (0.001 : ℝ)) ∧
      J ^ (p.ν₀ / 2) < J ^ (0.001 : ℝ) ∧
      |C| * J ^ (-0.1 : ℝ) ≤ c₀ / 4 ∧ |C| * J ^ (-0.0001 : ℝ) ≤ c₀ / 4 ∧
      |C| * J ^ (-(0.054 : ℝ)) < 1 / 2 := by
    filter_upwards [eventually_ge_atTop J₀, eventually_gt_atTop 1, eventually_endnorm_bound (K := p.B ^ 3) hν,
      (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt |C| (by norm_num : (-0.1 : ℝ) < 0) (by positivity :
        (0 : ℝ) < c₀ / 4)),
      (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt |C| (by norm_num : (-0.0001 : ℝ) < 0) (by positivity :
        (0 : ℝ) < c₀ / 4)),
      (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt |C| (by norm_num : (-(0.054 : ℝ)) < 0) (by norm_num :
        (0 : ℝ) < 1 / 2))] with J h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, Real.rpow_lt_rpow_of_exponent_lt h2 (by linarith), h4.le, h5.le, h6⟩
  have hμ : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-Numbers.sameSignExp) ≤ c₀ :=
    ((tendsto_rpow_neg_atTop (by unfold Numbers.sameSignExp; norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hc₀)
  filter_upwards [eventually_gt_atTop 0, hμ, QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB Ca
      (by positivity : (0 : ℝ) < c₀ / 2), QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hbulk,
    QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hJev,
    QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 (by norm_num : (0 : ℝ) < 0.1)]
    with M hM0 hμM hA hbl hJ hML
  refine ⟨hM0, hμM, hA, fun j => ?_, fun j => ?_⟩
  · obtain ⟨hr2, hr4⟩ := hbl 0
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp, pow_zero, mul_one] at hr2 hr4
    exact (QD.Lib.BulkInterval.bulkEnlargement_le hB hCbulk j hr2).trans hr4
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hJ j
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    set L := lengthJ M p.B j with hL
    have hL0 : 0 < L := one_pos.trans h2
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
    -- `L^{-0.046} ≤ M^{-0.46}` from `M ≤ L^{0.1}`
    have hLM : L ^ (-(0.046 : ℝ)) ≤ (M : ℝ) ^ (-Numbers.initialErrorExp) := by
      have h := Real.rpow_le_rpow_of_nonpos hMpos (hML j) (by unfold Numbers.initialErrorExp; norm_num :
        -Numbers.initialErrorExp ≤ 0)
      rw [← Real.rpow_mul hL0.le] at h
      unfold Numbers.initialErrorExp at h ⊢
      convert h using 2
      norm_num
    have hsplit : |C| * L ^ (-0.1 : ℝ) = (|C| * L ^ (-(0.054 : ℝ))) * L ^ (-(0.046 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hL0]
      norm_num
    have hpos : 0 < L ^ (-(0.046 : ℝ)) := Real.rpow_pos_of_pos hL0 _
    have h01 : |C| * L ^ (-0.1 : ℝ) < (M : ℝ) ^ (-Numbers.initialErrorExp) / 2 := by
      rw [hsplit]
      have := mul_lt_mul_of_pos_right h7 hpos
      linarith
    refine ⟨h01, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2.le
      (by norm_num)) (abs_nonneg C)) h01⟩

end QD.M9EventClaim
