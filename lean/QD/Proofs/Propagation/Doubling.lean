module

public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 11.1: the doubling times and telescoping over doubling intervals

proof of Proposition 11.1 (Step 1). With `h(t) = (1 - t + η)^{-1/2}` and `h_J = h(s_J)`, the `k`th doubling time is
`a_k = 1 + η - h_J^{-2} 4^{-k}`, so that `h(a_k) = 2^k h_J`. Every time `t ≥ a_0` before `1 + η` lies in some `[a_k, a_{k+1})`.
A quantity whose change on each doubling interval `[a_k, a_{k+1}]` (up to a stop `T`) is at most `β_k` changes between any two
times `x ≤ y ≤ T` by at most the sum of `β` over the intervals met; for `β_k = c (2^k h_J)^{-p}` the sum is geometric.
-/

@[expose] public section

open Filter Topology

namespace QD.Propagation

/-! ### Telescoping -/

/-- **Telescoping over consecutive intervals.** If `d` satisfies the triangle inequality up to `T` and `d x y ≤ β k` for
`a_k ≤ x ≤ y ≤ a_{k+1}`, `y ≤ T`, then `d x y` is at most the sum of `β` over the intervals `k, …, k + j` met. -/
theorem le_sum_of_chain {a : ℕ → ℝ} {d : ℝ → ℝ → ℝ} {T : ℝ} {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (htri : ∀ x y z, x ≤ y → y ≤ z → z ≤ T → d x z ≤ d x y + d y z)
    (hstep : ∀ k x y, a k ≤ x → x ≤ y → y ≤ a (k + 1) → y ≤ T → d x y ≤ β k) :
    ∀ j k x y, a k ≤ x → x ≤ y → y ≤ a (k + j + 1) → y ≤ T →
      d x y ≤ ∑ i ∈ Finset.range (j + 1), β (k + i) := by
  intro j
  induction j with
  | zero =>
    intro k x y hx hxy hy hyT
    simpa using hstep k x y hx hxy hy hyT
  | succ j ih =>
    intro k x y hx hxy hy hyT
    have hsum : ∑ i ∈ Finset.range (j + 1 + 1), β (k + i) =
        ∑ i ∈ Finset.range (j + 1), β (k + i) + β (k + (j + 1)) := Finset.sum_range_succ _ _
    have hnn : 0 ≤ ∑ i ∈ Finset.range (j + 1), β (k + i) := Finset.sum_nonneg fun i _ => hβ _
    rw [hsum]
    set m := a (k + j + 1) with hm
    rcases le_or_gt y m with hym | hym
    · have := ih k x y hx hxy hym hyT
      linarith [hβ (k + (j + 1))]
    · have hy' : y ≤ a (k + (j + 1) + 1) := by
        have e : k + (j + 1) + 1 = k + (j + 1) + 1 := rfl
        simpa [Nat.add_assoc] using hy
      rcases le_or_gt m x with hmx | hmx
      · have hmx' : a (k + (j + 1)) ≤ x := by simpa [hm, Nat.add_assoc] using hmx
        have := hstep (k + (j + 1)) x y hmx' hxy hy' hyT
        linarith
      · have h1 := ih k x m hx hmx.le le_rfl (hym.le.trans hyT)
        have hma : a (k + (j + 1)) ≤ m := by simp [hm, Nat.add_assoc]
        have h2 := hstep (k + (j + 1)) m y hma hym.le hy' hyT
        have h3 := htri x m y hmx.le hym.le hyT
        linarith

/-- The geometric sum `∑_{i ≤ j} c (2^{k+i} h)^{-p} ≤ c (2^k h)^{-p} / (1 - 2^{-p})`. -/
theorem sum_geom_le {c h p : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hp : 0 < p) (j k : ℕ) :
    ∑ i ∈ Finset.range (j + 1), c * ((2 : ℝ) ^ (k + i) * h) ^ (-p) ≤
      c * ((2 : ℝ) ^ k * h) ^ (-p) / (1 - (2 : ℝ) ^ (-p)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ i : ℕ, c * ((2 : ℝ) ^ (k + i) * h) ^ (-p) = c * ((2 : ℝ) ^ k * h) ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i := by
    intro i
    have h2k : (0 : ℝ) ≤ 2 ^ k * h := by positivity
    rw [pow_add, mul_comm ((2 : ℝ) ^ k) ((2 : ℝ) ^ i), mul_assoc, Real.mul_rpow (by positivity) h2k,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-p)),
      ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ) (-p)]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hA : 0 ≤ c * ((2 : ℝ) ^ k * h) ^ (-p) := mul_nonneg hc (Real.rpow_nonneg (by positivity) _)
  have hgeom : ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-p)) ^ i ≤ 1 / (1 - (2 : ℝ) ^ (-p)) := by
    rw [geom_sum_eq hr1.ne]
    have e : (((2 : ℝ) ^ (-p)) ^ (j + 1) - 1) / ((2 : ℝ) ^ (-p) - 1) =
        (1 - ((2 : ℝ) ^ (-p)) ^ (j + 1)) / (1 - (2 : ℝ) ^ (-p)) := by
      rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ) ((2 : ℝ) ^ (-p)), neg_div_neg_eq]
    rw [e]
    have : 0 ≤ ((2 : ℝ) ^ (-p)) ^ (j + 1) := pow_nonneg hr0 _
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc c * ((2 : ℝ) ^ k * h) ^ (-p) * ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-p)) ^ i
      ≤ c * ((2 : ℝ) ^ k * h) ^ (-p) * (1 / (1 - (2 : ℝ) ^ (-p))) := mul_le_mul_of_nonneg_left hgeom hA
    _ = c * ((2 : ℝ) ^ k * h) ^ (-p) / (1 - (2 : ℝ) ^ (-p)) := by ring

/-! ### The doubling times -/

/-- The `k`th doubling time `a_k = 1 + η - h_J^{-2} 4^{-k}`, at which `h = 2^k h_J`. -/
noncomputable def dTime (η hJ : ℝ) (k : ℕ) : ℝ :=
  1 + η - hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ k

lemma dTime_lt (η : ℝ) {hJ : ℝ} (hJ0 : 0 < hJ) (k : ℕ) : dTime η hJ k < 1 + η := by
  unfold dTime
  have : 0 < hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ k := by positivity
  linarith

lemma dTime_mono (η : ℝ) {hJ : ℝ} (hJ0 : 0 < hJ) : Monotone (dTime η hJ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold dTime
  have h0 : 0 < hJ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  have : hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) ≤ hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ k := by
    rw [pow_succ]
    have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    nlinarith
  linarith

lemma tendsto_dTime (η : ℝ) (hJ : ℝ) : Tendsto (dTime η hJ) atTop (𝓝 (1 + η)) := by
  have h4 : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := (tendsto_const_nhds (x := 1 + η)).sub (h4.const_mul (hJ ^ (-2 : ℝ)))
  rw [mul_zero, sub_zero] at this
  exact this

/-- The height at the `k`th doubling time: `h(a_k) = 2^k h_J`. -/
lemma heightLength_dTime (η : ℝ) {hJ : ℝ} (hJ0 : 0 < hJ) (k : ℕ) :
    heightLength (1 - dTime η hJ k) η = (2 : ℝ) ^ k * hJ := by
  unfold heightLength dTime
  have e : 1 - (1 + η - hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ k) + η = hJ ^ (-2 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
  rw [e, Real.mul_rpow (Real.rpow_nonneg hJ0.le _) (by positivity), ← Real.rpow_mul hJ0.le]
  have h4 : ((1 / 4 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1
    ring
  rw [h4, show (-2 : ℝ) * -(1 / 2) = 1 by norm_num, Real.rpow_one, mul_comm]

/-- At `k = 0` the doubling time is `s_J`, when `h_J = h(s_J)`. -/
lemma dTime_zero {η sJ : ℝ} (hpos : 0 < 1 - sJ + η) : dTime η (heightLength (1 - sJ) η) 0 = sJ := by
  unfold dTime heightLength
  rw [pow_zero, mul_one, ← Real.rpow_mul hpos.le, show (-(1 / 2 : ℝ)) * -2 = 1 by norm_num, Real.rpow_one]
  ring

/-- Every time `t ∈ [a_0, 1 + η)` lies in a doubling interval `[a_k, a_{k+1})`. -/
lemma exists_dTime_le (η : ℝ) {hJ : ℝ} {t : ℝ} (h0 : dTime η hJ 0 ≤ t) (h1 : t < 1 + η) :
    ∃ k, dTime η hJ k ≤ t ∧ t < dTime η hJ (k + 1) := by
  have hex : ∃ m, t < dTime η hJ m := ((tendsto_dTime η hJ).eventually (lt_mem_nhds h1)).exists
  classical
  set m := Nat.find hex with hm
  have hmt : t < dTime η hJ m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hmt
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [hk] at hmt
  refine ⟨k, ?_, hmt⟩
  exact not_lt.1 (Nat.find_min hex (show k < Nat.find hex by omega))

end QD.Propagation
