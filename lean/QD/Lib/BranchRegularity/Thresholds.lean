module

public import QD.Defs.M4.Tests
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Persistence: the data of the tests change finitely often and from the right

Proposition 8.11, Definition 8.10 ("The test maxima are continuous between the finitely many
changes of data and tests"). The discrete data of the tests at a time, the doubling interval of the boxes of the continuation and
the largest order `q_max` with jumps, are right-continuous: they do not change just after any time. The lengths `h`, `h̃` and the
thresholds are continuous where they are defined.
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped NNReal

namespace QD.Lib.BranchRegularity

/-- The floor of a continuous function that does not decrease to the right of `t` is constant just after `t`. -/
lemma eventually_floor_eq {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (hmono : ∀ q, t ≤ q → f t ≤ f q)
    (h0 : 0 ≤ f t) : ∀ᶠ q in 𝓝[>] t, ⌊f q⌋₊ = ⌊f t⌋₊ := by
  have hlt : ∀ᶠ q in 𝓝 t, f q < ⌊f t⌋₊ + 1 :=
    hf.eventually (gt_mem_nhds (Nat.lt_floor_add_one (f t)))
  filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with q hq htq
  have hle := hmono q (le_of_lt htq)
  refine le_antisymm ?_ (Nat.floor_le_floor hle)
  exact Nat.le_of_lt_succ ((Nat.floor_lt (h0.trans hle)).2 (by exact_mod_cast hq))

/-- Just after `t`, no time of a finite set lies in `(t, q]`. -/
lemma eventually_filter_le_eq (T : Finset ℝ≥0) (t : ℝ≥0) :
    ∀ᶠ q in 𝓝[>] t, T.filter (fun u => u ≤ q) = T.filter (fun u => u ≤ t) := by
  have h : ∀ u ∈ T.filter (fun u => t < u), ∀ᶠ q in 𝓝[>] t, q < u := fun u hu =>
    nhdsWithin_le_nhds (gt_mem_nhds (Finset.mem_filter.1 hu).2)
  filter_upwards [(Finset.eventually_all (T.filter fun u => t < u)).2 h, self_mem_nhdsWithin] with q hq htq
  ext u
  simp only [Finset.mem_filter]
  refine and_congr_right fun huT => ⟨fun huq => ?_, fun hut => hut.trans (le_of_lt htq)⟩
  by_contra hut
  exact absurd huq (not_le.2 (hq u (Finset.mem_filter.2 ⟨huT, lt_of_not_ge hut⟩)))

/-- `h(t) = (1 - t + η)^{-1/2}` is continuous where `1 - t + η > 0`. -/
lemma continuousAt_heightLength {η t : ℝ} (h : 0 < 1 - t + η) :
    ContinuousAt (fun s : ℝ => heightLength (1 - s) η) t := by
  unfold heightLength
  exact ((continuousAt_const.sub continuousAt_id).add continuousAt_const).rpow_const (Or.inl h.ne')

/-- `h` does not decrease in time. -/
lemma heightLength_mono {η s t : ℝ} (hs : 0 < 1 - t + η) (hst : s ≤ t) :
    heightLength (1 - s) η ≤ heightLength (1 - t) η := by
  unfold heightLength
  exact Real.rpow_le_rpow_of_nonpos hs (by linarith) (by norm_num)

lemma heightLength_pos {η t : ℝ} (h : 0 < 1 - t + η) : 0 < heightLength (1 - t) η :=
  Real.rpow_pos_of_pos h _

/-- **The doubling interval of the boxes does not change just after a time** of `[s_in, s_fin)`. -/
lemma eventually_doublingStart_eq {η sIn sFin t : ℝ} (hin : sIn ≤ t) (ht : 0 < 1 - t + η) :
    ∀ᶠ q in 𝓝[>] t, M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - q) η) =
      M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - t) η) := by
  have hpos : 0 < 1 - sIn + η := by linarith
  have hIn := heightLength_pos hpos
  set f : ℝ → ℝ := fun s => Real.logb 2 (heightLength (1 - s) η / heightLength (1 - sIn) η) with hf
  have hfc : ContinuousAt f t := by
    refine ContinuousAt.logb ((continuousAt_heightLength ht).div_const _) ?_
    exact (div_pos (heightLength_pos ht) hIn).ne'
  -- monotonicity just after `t`, as long as `1 - q + η > 0`
  have hnear : ∀ᶠ q in 𝓝[>] t, 0 < 1 - q + η :=
    nhdsWithin_le_nhds (((continuousAt_const.sub continuousAt_id).add continuousAt_const).eventually
      (lt_mem_nhds ht))
  have hmono : ∀ q, t ≤ q → 0 < 1 - q + η → f t ≤ f q := by
    intro q htq hq
    refine Real.logb_le_logb_of_le (by norm_num) (div_pos (heightLength_pos ht) hIn) ?_
    exact div_le_div_of_nonneg_right (heightLength_mono hq htq) hIn.le
  have h0 : 0 ≤ f t := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [le_div_iff₀ hIn, one_mul]
    exact heightLength_mono ht hin
  -- the floor, through a version of `f` that is monotone everywhere to the right
  set f' : ℝ → ℝ := fun q => if 0 < 1 - q + η then f q else f t + ⌊f t⌋₊ + 1 with hf'
  have e1 : f' t = f t := ite_eq_left ht
  have hf'c : ContinuousAt f' t := by
    refine hfc.congr ?_
    filter_upwards [((continuousAt_const.sub continuousAt_id).add continuousAt_const).eventually
      (lt_mem_nhds ht)] with q hq
    exact (ite_eq_left hq).symm
  have hf'mono : ∀ q, t ≤ q → f' t ≤ f' q := by
    intro q htq
    rw [e1]
    by_cases hq : 0 < 1 - q + η
    · rw [show f' q = f q from ite_eq_left hq]
      exact hmono q htq hq
    · rw [show f' q = f t + ⌊f t⌋₊ + 1 from ite_eq_right hq]
      have : (0 : ℝ) ≤ ⌊f t⌋₊ := Nat.cast_nonneg _
      linarith
  have hfl := eventually_floor_eq hf'c hf'mono (by rw [e1]; exact h0)
  filter_upwards [hfl, hnear] with q hq hq'
  rw [e1, show f' q = f q from ite_eq_left hq'] at hq
  unfold M4.doublingStart M4.doublingIndex
  rw [show Real.logb 2 (heightLength (1 - q) η / heightLength (1 - sIn) η) = f q from rfl, hq]

/-- **The largest order does not change just after a time.** -/
lemma eventually_qmax_eq {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn : ℕ}
    (hq : ∀ t, qmax t = qmaxIn - 3 * (T.filter fun u => u ≤ t).card) (t : ℝ≥0) :
    ∀ᶠ q in 𝓝[>] t, qmax q = qmax t := by
  filter_upwards [eventually_filter_le_eq T t] with q hq'
  rw [hq, hq, hq']

end QD.Lib.BranchRegularity
