module

public import QD.Statements.M9.M9ErrorboundsClaim
public import QD.Lib.BulkInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proof of claim `M9ErrorboundsClaim` (proof of Theorem 3.3)

With `x = M^{0.9}` one has `J_i = exp(x B^i)`. Since `B^i ≥ 1 + i(B - 1)`, the sums of the negative powers of `J_i` are at most
`2 exp(-cx)`, and `∑ (log J_{i+1})^{-0.47}` is a geometric series of ratio `B^{-0.47}` times `M^{-0.423}`. Both error bounds are
then at most `M^{-0.45}`, resp. `M^{-0.41}`, for large `M`, since `0.46 > 0.45` and `0.423 > 0.41`.
-/

public section

open Filter Topology

namespace QD.M9ErrorboundsClaim

/-- `∑_{i<j} exp(-c x B^i) ≤ 2 exp(-cx)` once `c (B - 1) x ≥ log 2`. -/
lemma sum_exp_le {B c x : ℝ} (hB : 1 < B) (hc : 0 < c) (hx : 0 ≤ x) (h : Real.log 2 ≤ c * (B - 1) * x) (j : ℕ) :
    ∑ i ∈ Finset.range j, Real.exp (-(c * x * B ^ i)) ≤ 2 * Real.exp (-(c * x)) := by
  have hr : Real.exp (-(c * (B - 1) * x)) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (neg_le_neg h)
    rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, inv_eq_one_div] at this
  have hterm : ∀ i : ℕ, Real.exp (-(c * x * B ^ i)) ≤ Real.exp (-(c * x)) * (1 / 2) ^ i := by
    intro i
    have hbern : 1 + (i : ℝ) * (B - 1) ≤ B ^ i := by
      have := one_add_mul_le_pow (a := B - 1) (by linarith) i
      rwa [add_sub_cancel] at this
    calc Real.exp (-(c * x * B ^ i))
        ≤ Real.exp (-(c * x) + (i : ℝ) * -(c * (B - 1) * x)) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hbern (mul_nonneg hc.le hx)
          linarith
      _ = Real.exp (-(c * x)) * Real.exp (-(c * (B - 1) * x)) ^ i := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ Real.exp (-(c * x)) * (1 / 2) ^ i := by gcongr
  calc ∑ i ∈ Finset.range j, Real.exp (-(c * x * B ^ i))
      ≤ ∑ i ∈ Finset.range j, Real.exp (-(c * x)) * (1 / 2) ^ i := Finset.sum_le_sum fun i _ => hterm i
    _ = Real.exp (-(c * x)) * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(c * x)) * 2 := by gcongr; exact sum_geometric_two_le j
    _ = 2 * Real.exp (-(c * x)) := mul_comm _ _

/-- The condition of `sum_exp_le` holds for large `M`. -/
lemma eventually_log_two_le {B c : ℝ} (hB : 1 < B) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop, Real.log 2 ≤ c * (B - 1) * (M : ℝ) ^ (0.9 : ℝ) :=
  (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (mul_pos hc (sub_pos.2 hB))).eventually_ge_atTop _

/-- `M^s exp(-c M^{0.9}) → 0`. -/
lemma tendsto_rpow_mul_exp {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ s * Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ)))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / 0.9) c hc).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp tendsto_natCast_atTop_atTop)
  refine h.congr fun M => ?_
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_div_cancel₀ s (by norm_num : (0.9 : ℝ) ≠ 0), neg_mul]

/-- `M^{-a} → 0` for `a > 0`. -/
lemma tendsto_natCast_rpow_neg {a : ℝ} (ha : 0 < a) : Tendsto (fun M : ℕ => (M : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

/-- `J_i^{-c} = exp(-c M^{0.9} B^i)`. -/
lemma lengthJ_rpow_neg (M : ℕ) (B c : ℝ) (i : ℕ) :
    lengthJ M B i ^ (-c) = Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ) * B ^ i)) := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, Numbers.lengthExp]
  congr 1
  ring

/-- `J_{i+1}^{-c} ≤ exp(-c M^{0.9} B^i)`. -/
lemma lengthJ_succ_rpow_neg_le (M : ℕ) {B c : ℝ} (hB : 1 ≤ B) (hc : 0 ≤ c) (i : ℕ) :
    lengthJ M B (i + 1) ^ (-c) ≤ Real.exp (-(c * (M : ℝ) ^ (0.9 : ℝ) * B ^ i)) := by
  rw [lengthJ_rpow_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB i.le_succ)
    (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg M) _))

/-- `(log J_{i+1})^{-0.47} = M^{-0.423} (B^{-0.47})^{i+1}`. -/
lemma log_lengthJ_rpow (M : ℕ) {B : ℝ} (hB : 0 ≤ B) (i : ℕ) :
    Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) = (M : ℝ) ^ (-(0.423 : ℝ)) * (B ^ (-(0.47 : ℝ))) ^ (i + 1) := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, Real.log_exp, Numbers.lengthExp,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) (pow_nonneg hB _), ← Real.rpow_mul (Nat.cast_nonneg M),
    Real.rpow_pow_comm hB]
  norm_num

/-- `∑_{i<j} q^{i+1} ≤ q (1 - q)⁻¹` for `0 ≤ q < 1`. -/
lemma sum_pow_succ_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, q ^ (i + 1) ≤ q * (1 - q)⁻¹ := by
  have h : ∑ i ∈ Finset.range j, q ^ i ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq1]
    exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ fun i _ => pow_nonneg hq i
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hq

/-- `a ≤ M^{-t}` follows from `M^t a ≤ 1`. -/
lemma le_rpow_neg_of_mul_le_one {m a t : ℝ} (hm : 0 < m) (h : m ^ t * a ≤ 1) : a ≤ m ^ (-t) := by
  rw [Real.rpow_neg hm.le, ← one_div, le_div_iff₀' (Real.rpow_pos_of_pos hm t)]
  exact h

/-- The density bound `𝖺_j ≤ M^{-0.45}`, for large `M` and every `j`. -/
lemma eventually_errorBoundA_le {B : ℝ} (hB : 1 < B) (Ca : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ j, errorBoundA M B Ca j ≤ (M : ℝ) ^ (-(0.45 : ℝ)) := by
  have hlim : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-(0.01 : ℝ)) +
      |Ca| * (2 * ((M : ℝ) ^ (0.45 : ℝ) * Real.exp (-(0.1 * (M : ℝ) ^ (0.9 : ℝ)))) +
        2 * ((M : ℝ) ^ (0.45 : ℝ) * Real.exp (-(0.0001 * (M : ℝ) ^ (0.9 : ℝ)))))) atTop
      (𝓝 (2 * 0 + |Ca| * (2 * 0 + 2 * 0))) :=
    ((tendsto_natCast_rpow_neg (by norm_num)).const_mul 2).add
      ((((tendsto_rpow_mul_exp (by norm_num) _).const_mul 2).add
        ((tendsto_rpow_mul_exp (by norm_num) _).const_mul 2)).const_mul _)
  have hev := hlim.eventually_le_const (u := 1) (by simp)
  filter_upwards [hev, eventually_log_two_le hB (c := 0.1) (by norm_num),
    eventually_log_two_le hB (c := 0.0001) (by norm_num), eventually_gt_atTop 0] with M h1 h2 h3 hM j
  have hm : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hx : (0 : ℝ) ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.rpow_nonneg hm.le _
  have hsum : ∑ i ∈ Finset.range j, (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) ≤
      2 * Real.exp (-(0.1 * (M : ℝ) ^ (0.9 : ℝ))) + 2 * Real.exp (-(0.0001 * (M : ℝ) ^ (0.9 : ℝ))) := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp_rw [lengthJ_rpow_neg]
      exact sum_exp_le hB (by norm_num) hx h2 j
    · exact (Finset.sum_le_sum fun i _ => lengthJ_succ_rpow_neg_le M hB.le (by norm_num) i).trans
        (sum_exp_le hB (by norm_num) hx h3 j)
  have hnn : 0 ≤ ∑ i ∈ Finset.range j, (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) :=
    Finset.sum_nonneg fun i _ => by
      rw [lengthJ_rpow_neg]
      exact add_nonneg (Real.exp_pos _).le
        (by rw [lengthJ_rpow_neg]; exact (Real.exp_pos _).le)
  unfold errorBoundA
  rw [Numbers.initialErrorExp, Numbers.flowIncrementExp, Numbers.removalIncrementExp]
  refine (add_le_add le_rfl (mul_le_mul (le_abs_self Ca) hsum hnn (abs_nonneg _))).trans
    (le_rpow_neg_of_mul_le_one hm (le_of_eq_of_le ?_ h1))
  have hpow : (M : ℝ) ^ (-(0.01 : ℝ)) = (M : ℝ) ^ (0.45 : ℝ) * (M : ℝ) ^ (-(0.46 : ℝ)) := by
    rw [← Real.rpow_add hm]
    norm_num
  rw [hpow]
  ring

/-- The form bound `𝖾_j ≤ M^{-0.41}`, for large `M` and every `j`. -/
lemma eventually_errorBoundE_le {B γ₃ : ℝ} (hB : 1 < B) (hγ : 0 < γ₃) (Ce : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ j, errorBoundE M B Ce γ₃ j ≤ (M : ℝ) ^ (-(0.41 : ℝ)) := by
  have hB0 : 0 ≤ B := by linarith
  set q : ℝ := B ^ (-(0.47 : ℝ)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hB0 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB (by norm_num)
  set K : ℝ := q * (1 - q)⁻¹ with hK
  have hlim : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-(0.05 : ℝ)) +
      |Ce| * (K * (M : ℝ) ^ (-(0.013 : ℝ)) +
        2 * ((M : ℝ) ^ (0.41 : ℝ) * Real.exp (-(γ₃ * (M : ℝ) ^ (0.9 : ℝ)))))) atTop
      (𝓝 (2 * 0 + |Ce| * (K * 0 + 2 * 0))) :=
    ((tendsto_natCast_rpow_neg (by norm_num)).const_mul 2).add
      ((((tendsto_natCast_rpow_neg (by norm_num)).const_mul K).add
        ((tendsto_rpow_mul_exp hγ _).const_mul 2)).const_mul _)
  have hev := hlim.eventually_le_const (u := 1) (by simp)
  filter_upwards [hev, eventually_log_two_le hB hγ, eventually_gt_atTop 0] with M h1 h2 hM j
  have hm : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hx : (0 : ℝ) ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.rpow_nonneg hm.le _
  have hsum : ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) + lengthJ M B (i + 1) ^ (-γ₃)) ≤
      (M : ℝ) ^ (-(0.423 : ℝ)) * K + 2 * Real.exp (-(γ₃ * (M : ℝ) ^ (0.9 : ℝ))) := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · simp_rw [log_lengthJ_rpow M hB0, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_pow_succ_le hq0 hq1 j) (Real.rpow_nonneg hm.le _)
    · exact (Finset.sum_le_sum fun i _ => lengthJ_succ_rpow_neg_le M hB.le hγ.le i).trans
        (sum_exp_le hB hγ hx h2 j)
  have hnn : 0 ≤ ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M B (i + 1)) ^ (-(0.47 : ℝ)) + lengthJ M B (i + 1) ^ (-γ₃)) :=
    Finset.sum_nonneg fun i _ => by
      rw [log_lengthJ_rpow M hB0, lengthJ_rpow_neg]
      exact add_nonneg (mul_nonneg (Real.rpow_nonneg hm.le _) (pow_nonneg hq0 _)) (Real.exp_pos _).le
  unfold errorBoundE
  rw [Numbers.initialErrorExp, Numbers.gluingIncrementExp]
  refine (add_le_add le_rfl (mul_le_mul (le_abs_self Ce) hsum hnn (abs_nonneg _))).trans
    (le_rpow_neg_of_mul_le_one hm (le_of_eq_of_le ?_ h1))
  have hpow : (M : ℝ) ^ (-(0.05 : ℝ)) = (M : ℝ) ^ (0.41 : ℝ) * (M : ℝ) ^ (-(0.46 : ℝ)) := by
    rw [← Real.rpow_add hm]
    norm_num
  have hpow' : (M : ℝ) ^ (-(0.013 : ℝ)) = (M : ℝ) ^ (0.41 : ℝ) * (M : ℝ) ^ (-(0.423 : ℝ)) := by
    rw [← Real.rpow_add hm]
    norm_num
  rw [hpow, hpow']
  ring

theorem proof : QD.M9ErrorboundsClaim.Stmt := by
  intro B γ₃ hB hγ Ca Ce
  obtain ⟨M₀, h⟩ := eventually_atTop.1 ((eventually_errorBoundA_le hB Ca).and (eventually_errorBoundE_le hB hγ Ce))
  refine ⟨M₀, fun M hM j => ?_⟩
  rw [Numbers.densityBoundExp, Numbers.formBoundExp]
  exact ⟨(h M hM).1 j, (h M hM).2 j⟩

end QD.M9ErrorboundsClaim
