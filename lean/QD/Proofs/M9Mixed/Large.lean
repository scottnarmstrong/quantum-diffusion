module

public import QD.Defs.Setting.Lengths
public import QD.Lib.BulkInterval
public import QD.Lib.ErrorBoundForm
public import QD.Lib.ErrorBoundSmall

/-!
# The largeness conditions on `J` and `M` (Lemma 14.23)
-/

public section

open Filter Topology

namespace QD.M9Mixed

/-- The conditions on the length. -/
lemma eventually_length (K ν Cev b : ℝ) (hν : 0 < ν) :
    ∀ᶠ J : ℝ in atTop, K ≤ J ∧ 1000 ≤ J ∧ 2 ≤ J ^ (ν / 4) ∧ |Cev| ≤ J ^ (ν / 2) ∧ |Cev| ≤ J ∧
      J ^ (203 * b + 5) * Real.exp (-J) ≤ 1 / 2 := by
  have h : ∀ᶠ J : ℝ in atTop, J ^ (203 * b + 5) * Real.exp (-J) ≤ 1 / 2 := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (203 * b + 5) 1 one_pos
    refine (h0.eventually_le_const (u := 1 / 2) (by norm_num)).mono fun J hJ => ?_
    rwa [neg_one_mul] at hJ
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (1000 : ℝ),
    (tendsto_rpow_atTop (show 0 < ν / 4 by linarith)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show 0 < ν / 2 by linarith)).eventually_ge_atTop |Cev|,
    eventually_ge_atTop |Cev|, h] with J h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- `𝖺_j ≤ M^{-0.41}` at every level, for `M` large. -/
lemma eventually_boundA {B : ℝ} (hB : 2 ≤ B) (Ca Cev : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ,
      (if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
        else errorBoundA M B Ca (j - 1) +
          Cev * (lengthJ M B (j - 1) ^ (-(0.1 : ℝ)) + lengthJ M B j ^ (-(0.0001 : ℝ)))) ≤
        (M : ℝ) ^ (-(0.41 : ℝ)) := by
  set r : ℕ → ℝ := fun M => Real.exp (-(0.0001 * (M : ℝ) ^ (0.9 : ℝ))) with hr
  have h1 : Tendsto r atTop (𝓝 0) := QD.Lib.ErrorBoundSmall.tendsto_exp_neg_length (by norm_num)
  have h2 : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.41 : ℝ) * r M) atTop (𝓝 0) :=
    QD.Lib.ErrorBoundForm.tendsto_rpow_mul_exp (by norm_num) _
  have h3 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(0.05 : ℝ))) atTop (𝓝 0) :=
    QD.Lib.ErrorBoundForm.tendsto_natCast_rpow_neg (by norm_num)
  have hlim : Tendsto (fun M : ℕ => 2 * (M : ℝ) ^ (-(0.05 : ℝ)) +
      (4 * |Ca| + 2 * |Cev|) * ((M : ℝ) ^ (0.41 : ℝ) * r M)) atTop (𝓝 (2 * 0 + (4 * |Ca| + 2 * |Cev|) * 0)) :=
    (h3.const_mul 2).add (h2.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_le_const (u := 1) one_pos, h1.eventually_le_const (u := 1 / 2) (by norm_num),
    eventually_ge_atTop 1] with M hM hr2 hM1 j
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hr0 : 0 ≤ r M := (Real.exp_pos _).le
  have hrc : ∀ c : ℝ, 0.0001 ≤ c → ∀ i, lengthJ M B i ^ (-c) ≤ r M ^ (i + 1) := by
    intro c hc i
    refine (QD.Lib.ErrorBoundSmall.lengthJ_rpow_neg_le M hB (by linarith) i).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hM0.le _)))
  have hr1 : ∀ c : ℝ, 0.0001 ≤ c → ∀ i, lengthJ M B i ^ (-c) ≤ r M := fun c hc i =>
    (hrc c hc i).trans (pow_le_of_le_one hr0 (hr2.trans (by norm_num)) (Nat.succ_ne_zero _))
  have hJ0 : ∀ i, 0 ≤ lengthJ M B i := fun i => by
    rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact (Real.exp_pos _).le
  have hfinal : 2 * (M : ℝ) ^ (-(0.46 : ℝ)) + (4 * |Ca| + 2 * |Cev|) * r M ≤ (M : ℝ) ^ (-(0.41 : ℝ)) := by
    refine QD.Lib.ErrorBoundForm.le_rpow_neg_of_mul_le_one hM0 (le_trans (le_of_eq ?_) hM)
    have e : (M : ℝ) ^ (0.41 : ℝ) * (M : ℝ) ^ (-(0.46 : ℝ)) = (M : ℝ) ^ (-(0.05 : ℝ)) := by
      rw [← Real.rpow_add hM0]
      norm_num
    rw [← e]
    ring
  refine le_trans ?_ hfinal
  have hCa := abs_nonneg Ca
  have hCv := abs_nonneg Cev
  split_ifs with hj
  · rw [Numbers.initialErrorExp]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) hr0)
  have hsum : ∑ i ∈ Finset.range (j - 1),
      (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) ≤ 4 * r M := by
    rw [Finset.sum_add_distrib, show 4 * r M = 2 * r M + 2 * r M by ring]
    refine add_le_add ?_ ?_
    · exact (Finset.sum_le_sum fun i _ => hrc 0.1 (by norm_num) i).trans
        (QD.Lib.ErrorBoundSmall.sum_pow_succ_le_two_mul hr0 hr2 _)
    · refine (Finset.sum_le_sum fun i _ => ?_).trans
        (QD.Lib.ErrorBoundSmall.sum_pow_succ_le_two_mul hr0 hr2 (j - 1))
      exact (hrc 0.0001 le_rfl (i + 1)).trans
        (pow_le_pow_of_le_one hr0 (hr2.trans (by norm_num)) (Nat.le_succ _))
  have hnn : 0 ≤ ∑ i ∈ Finset.range (j - 1),
      (lengthJ M B i ^ (-(0.1 : ℝ)) + lengthJ M B (i + 1) ^ (-(0.0001 : ℝ))) :=
    Finset.sum_nonneg fun i _ => add_nonneg (Real.rpow_nonneg (hJ0 _) _) (Real.rpow_nonneg (hJ0 _) _)
  have hA : errorBoundA M B Ca (j - 1) ≤ 2 * (M : ℝ) ^ (-(0.46 : ℝ)) + |Ca| * (4 * r M) := by
    unfold errorBoundA
    rw [Numbers.initialErrorExp, Numbers.flowIncrementExp, Numbers.removalIncrementExp]
    exact add_le_add le_rfl (mul_le_mul (le_abs_self Ca) hsum hnn (abs_nonneg _))
  have hC : Cev * (lengthJ M B (j - 1) ^ (-(0.1 : ℝ)) + lengthJ M B j ^ (-(0.0001 : ℝ))) ≤
      |Cev| * (2 * r M) := by
    refine mul_le_mul (le_abs_self _) ?_ (add_nonneg (Real.rpow_nonneg (hJ0 _) _)
      (Real.rpow_nonneg (hJ0 _) _)) hCv
    have a := hr1 0.1 (by norm_num) (j - 1)
    have b := hr1 0.0001 le_rfl j
    linarith
  linarith

/-- The conditions on `M`. -/
lemma eventually_M {B γ₃ : ℝ} (hB : 2 ≤ B) (hγ : 0 < γ₃) (Ca Ce Cev J₁ : ℝ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ J₁ ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ∧ (M : ℝ) ^ (-(0.41 : ℝ)) ≤ ρ₀ ∧
      (Real.exp ((M : ℝ) ^ Numbers.lengthExp))⁻¹ ≤ (M : ℝ) ^ (-(0.43 : ℝ)) ∧
      (∀ j, errorBoundE M B Ce γ₃ j ≤ (M : ℝ) ^ (-(0.41 : ℝ))) ∧
      ∀ j : ℕ, (if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
        else errorBoundA M B Ca (j - 1) +
          Cev * (lengthJ M B (j - 1) ^ (-(0.1 : ℝ)) + lengthJ M B j ^ (-(0.0001 : ℝ)))) ≤
        (M : ℝ) ^ (-(0.41 : ℝ)) := by
  have h1 : ∀ᶠ M : ℕ in atTop, J₁ ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) := by
    refine Tendsto.eventually_ge_atTop (Real.tendsto_exp_atTop.comp ?_) _
    rw [Numbers.lengthExp]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp tendsto_natCast_atTop_atTop
  have h2 := (QD.Lib.ErrorBoundForm.tendsto_natCast_rpow_neg (a := 0.41) (by norm_num)).eventually_le_const hρ
  have h3 := (QD.Lib.ErrorBoundForm.tendsto_rpow_mul_exp (c := 1) one_pos 0.43).eventually_le_const (u := 1) one_pos
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3,
    QD.Lib.ErrorBoundForm.eventually_errorBoundE_le (B := B) (γ₃ := γ₃) (by linarith) hγ Ce,
    eventually_boundA hB Ca Cev] with M a1 a2 a3 a4 a5 a6
  have hM0 : (0 : ℝ) < M := by exact_mod_cast a1
  refine ⟨a1, a2, a3, ?_, a5, a6⟩
  refine QD.Lib.ErrorBoundForm.le_rpow_neg_of_mul_le_one hM0 (le_of_eq_of_le ?_ a4)
  rw [one_mul, Real.exp_neg, Numbers.lengthExp]

end QD.M9Mixed
