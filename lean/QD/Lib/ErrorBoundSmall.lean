module

public import QD.Lib.BulkInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Library: the density error bound `𝖺_j` of (3.3) is `o_M(1)`, uniformly in the level

§3.2. Since `B ≥ 2`, `J_i^{-c} ≤ (exp(-c M^{0.9}))^{i+1}`, so the sums in `𝖺_j` are
geometric.
-/

public section

open Filter Topology

namespace QD.Lib.ErrorBoundSmall

/-- `J_i^{-c} ≤ (exp(-c M^{0.9}))^{i+1}` for `B ≥ 2` and `c ≥ 0`. -/
lemma lengthJ_rpow_neg_le (M : ℕ) {B c : ℝ} (hB : 2 ≤ B) (hc : 0 ≤ c) (i : ℕ) :
    lengthJ M B i ^ (-c) ≤ Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ))) ^ (i + 1) := by
  have hpow : ((i + 1 : ℕ) : ℝ) ≤ B ^ i := by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := i))
    exact h1.trans (pow_le_pow_left₀ zero_le_two hB _)
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, Numbers.lengthExp, ← Real.exp_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg M) (0.9 : ℝ)))
  linarith

/-- `∑_{i<j} r^{i+1} ≤ 2r` for `0 ≤ r ≤ 1/2`. -/
lemma sum_pow_succ_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ Finset.range j, r ^ (i + 1) ≤ 2 * r := by
  have h : ∑ i ∈ Finset.range j, r ^ i ≤ 2 :=
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hr hr2 i).trans (sum_geometric_two_le j)
  simp_rw [pow_succ']
  rw [← Finset.mul_sum, mul_comm 2 r]
  exact mul_le_mul_of_nonneg_left h hr

/-- `exp(-c M^{0.9}) → 0` for `c > 0`. -/
lemma tendsto_exp_neg_length {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ => Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ)))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-- **`𝖺_j → 0` as `M → ∞`, uniformly in the level `j`**, for `B ≥ 2` and every constant `C_𝖺`. -/
lemma eventually_errorBoundA_le_of_pos {B : ℝ} (hB : 2 ≤ B) (Ca : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ j, errorBoundA M B Ca j ≤ ε := by
  set r : ℝ → ℕ → ℝ := fun c M => Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ))) with hr
  have h1 : Tendsto (r 0.1) atTop (𝓝 0) := tendsto_exp_neg_length (by norm_num)
  have h2 : Tendsto (r 0.0001) atTop (𝓝 0) := tendsto_exp_neg_length (by norm_num)
  have h3 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.46 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-(0.46 : ℝ)) + |Ca| * (2 * r 0.1 M + 2 * r 0.0001 M)) atTop
      (𝓝 (2 * 0 + |Ca| * (2 * 0 + 2 * 0))) :=
    (h3.const_mul 2).add (((h1.const_mul 2).add (h2.const_mul 2)).const_mul _)
  have hlim0 : (2 * 0 + |Ca| * (2 * 0 + 2 * 0) : ℝ) = 0 := by ring
  rw [hlim0] at hlim
  filter_upwards [hlim.eventually_le_const hε, h1.eventually_le_const (u := 1 / 2) (by norm_num),
    h2.eventually_le_const (u := 1 / 2) (by norm_num)] with M hM hr1 hr2 j
  have hr0 : ∀ c, 0 ≤ r c M := fun c => (Real.exp_pos _).le
  have hJ0 : ∀ i, 0 ≤ lengthJ M B i := fun i => by
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  have hsum : ∑ i ∈ Finset.range j, (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) ≤
      2 * r 0.1 M + 2 * r 0.0001 M := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · exact (Finset.sum_le_sum fun i _ => lengthJ_rpow_neg_le M hB (by norm_num) i).trans
        (sum_pow_succ_le_two_mul (hr0 _) hr1 j)
    · refine (Finset.sum_le_sum fun i _ => ?_).trans (sum_pow_succ_le_two_mul (hr0 _) hr2 j)
      exact (lengthJ_rpow_neg_le M hB (by norm_num) (i + 1)).trans
        (pow_le_pow_of_le_one (hr0 _) (hr2.trans (by norm_num)) (Nat.le_succ _))
  have hnn : 0 ≤ ∑ i ∈ Finset.range j, (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) :=
    Finset.sum_nonneg fun i _ => add_nonneg (Real.rpow_nonneg (hJ0 _) _) (Real.rpow_nonneg (hJ0 _) _)
  unfold errorBoundA
  rw [Numbers.initialErrorExp, Numbers.flowIncrementExp, Numbers.removalIncrementExp]
  exact (add_le_add le_rfl (mul_le_mul (le_abs_self Ca) hsum hnn (abs_nonneg _))).trans hM

end QD.Lib.ErrorBoundSmall
