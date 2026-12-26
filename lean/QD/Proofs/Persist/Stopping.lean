module

public import QD.Proofs.Persist.Exit
public import Mathlib.Probability.Process.Stopping

/-!
# Persistence: the exit time from a countable set of times

Proposition 8.11, Definition 8.10 ("Testing for strict violations at rational times on these
intervals and separately at their endpoints gives a stopping time in the right-continuous filtration"). The exit time computed
from the failures at the times of a countable set `D` (containing `s_fin`) is a stopping time of `ℱ.rightCont` as soon as the
failure at each time of `D` is known at that time. It equals the exit time `QD.M4.exitTime` of every path whose failures off `D`
are approached from the right by failures in `D` (the bounds are closed conditions on right-continuous paths).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.Persist

/-- The candidate stop at a time `q`: `q` itself if it is `s_fin` or a failure time in `[s_in, s_fin]`, and `⊤` otherwise. -/
noncomputable def candTime (sIn sFin : ℝ≥0) (ok : ℝ → Prop) (q : ℝ≥0) : WithTop ℝ≥0 :=
  open Classical in if q = sFin ∨ (sIn ≤ q ∧ q ≤ sFin ∧ ¬ ok q) then (q : WithTop ℝ≥0) else ⊤

/-- The exit time read on the times of `D`. -/
noncomputable def setExit (D : Set ℝ≥0) (sIn sFin : ℝ≥0) (ok : ℝ → Prop) : WithTop ℝ≥0 :=
  ⨅ q ∈ D, candTime sIn sFin ok q

section Stopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

lemma isStoppingTime_candTime {sIn sFin q : ℝ≥0} {ok : Ω → ℝ → Prop}
    (hq : sIn ≤ q → q ≤ sFin → MeasurableSet[ℱ q] {ω | ¬ ok ω q}) :
    IsStoppingTime ℱ fun ω => candTime sIn sFin (ok ω) q := by
  intro i
  by_cases hqi : q ≤ i
  · have e : {ω | candTime sIn sFin (ok ω) q ≤ i} = {ω | q = sFin ∨ (sIn ≤ q ∧ q ≤ sFin ∧ ¬ ok ω q)} := by
      ext ω
      simp only [candTime, Set.mem_ofPred_eq]
      split_ifs with h
      · simp only [WithTop.coe_le_coe, hqi, h]
      · simp only [top_le_iff, WithTop.coe_ne_top, h]
    rw [e]
    by_cases h1 : q = sFin
    · simp only [h1, true_or, Set.ofPred_true, MeasurableSet.univ]
    · by_cases h2 : sIn ≤ q ∧ q ≤ sFin
      · have e2 : {ω | q = sFin ∨ (sIn ≤ q ∧ q ≤ sFin ∧ ¬ ok ω q)} = {ω | ¬ ok ω q} := by
          ext ω; simp [h1, h2.1, h2.2]
        rw [e2]
        exact ℱ.mono hqi _ (hq h2.1 h2.2)
      · have e2 : {ω | q = sFin ∨ (sIn ≤ q ∧ q ≤ sFin ∧ ¬ ok ω q)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro (h | ⟨ha, hb, _⟩)
          · exact h1 h
          · exact h2 ⟨ha, hb⟩
        rw [e2]
        exact @MeasurableSet.empty _ (ℱ i)
  · have e : {ω | candTime sIn sFin (ok ω) q ≤ i} = ∅ := by
      ext ω
      simp only [candTime, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs
      · exact fun h => hqi (WithTop.coe_le_coe.1 h)
      · exact fun h => WithTop.coe_ne_top (top_le_iff.1 h)
    rw [e]
    exact @MeasurableSet.empty _ (ℱ i)

/-- **The exit time read on a countable set is a stopping time of `ℱ.rightCont`.** -/
theorem isStoppingTime_setExit {D : Set ℝ≥0} (hD : D.Countable) {sIn sFin : ℝ≥0} {ok : Ω → ℝ → Prop}
    (hok : ∀ q ∈ D, sIn ≤ q → q ≤ sFin → MeasurableSet[ℱ q] {ω | ¬ ok ω q}) :
    IsStoppingTime ℱ.rightCont fun ω => setExit D sIn sFin (ok ω) :=
  IsStoppingTime.biInf hD fun q hq i => ℱ.le_rightCont i _ (isStoppingTime_candTime (hok q hq) i)

end Stopping

section Pathwise

variable {D : Set ℝ≥0} {sIn sFin : ℝ≥0} {ok : ℝ → Prop}

lemma candTime_ge (h : sIn ≤ sFin) (q : ℝ≥0) :
    ((M4.exitTime sIn sFin ok).toNNReal : WithTop ℝ≥0) ≤ candTime sIn sFin ok q := by
  unfold candTime
  split_ifs with hq
  · refine WithTop.coe_le_coe.2 ?_
    have h0 : 0 ≤ M4.exitTime sIn sFin ok := (sIn.2).trans (QD.Lib.RegularStop.le_exitTime_self (NNReal.coe_le_coe.2 h))
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
    rcases hq with hq | ⟨h1, h2, h3⟩
    · rw [hq]; exact QD.Lib.RegularStop.exitTime_le
    · exact csInf_le QD.Lib.RegularStop.exitTime_set_bddBelow (Or.inl ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2, h3⟩)
  · exact le_top

/-- **The exit time read on `D` is the exit time**, for a path whose failures off `D` before `s_fin` are approached from the
right by failures at times of `D`. -/
theorem setExit_eq (h : sIn ≤ sFin) (hfin : sFin ∈ D)
    (hright : ∀ t : ℝ≥0, sIn ≤ t → t < sFin → t ∉ D → ¬ ok t → ∀ ε : ℝ, 0 < ε →
      ∃ q ∈ D, t < q ∧ (q : ℝ) < t + ε ∧ ¬ ok q) :
    setExit D sIn sFin ok = ((M4.exitTime sIn sFin ok).toNNReal : WithTop ℝ≥0) := by
  set e := M4.exitTime sIn sFin ok with he
  have hsIn : (sIn : ℝ) ≤ e := QD.Lib.RegularStop.le_exitTime_self (NNReal.coe_le_coe.2 h)
  have he0 : 0 ≤ e := sIn.2.trans hsIn
  have heFin : e ≤ sFin := QD.Lib.RegularStop.exitTime_le
  refine le_antisymm ?_ (le_iInf₂ fun q _ => candTime_ge h q)
  have hfinc : candTime sIn sFin ok sFin = (sFin : WithTop ℝ≥0) := ite_eq_left (Or.inl rfl)
  have hle_fin : setExit D sIn sFin ok ≤ sFin := (iInf₂_le sFin hfin).trans_eq hfinc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, setExit D sIn sFin ok = ρ :=
    WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle_fin) |>.imp fun _ h => h.symm
  rw [hρ, WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ he0]
  -- the bound at a time of `D` that fails
  have hD : ∀ q ∈ D, sIn ≤ q → q ≤ sFin → ¬ ok q → (ρ : ℝ) ≤ q := by
    intro q hq h1 h2 h3
    have : setExit D sIn sFin ok ≤ candTime sIn sFin ok q := iInf₂_le q hq
    rw [hρ] at this
    have hc : candTime sIn sFin ok q = (q : WithTop ℝ≥0) := by
      simp only [candTime]; exact ite_eq_left (Or.inr ⟨h1, h2, h3⟩)
    rw [hc, WithTop.coe_le_coe] at this
    exact NNReal.coe_le_coe.2 this
  have hρFin : (ρ : ℝ) ≤ sFin := by
    rw [hρ] at hle_fin; exact NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 hle_fin)
  rcases eq_or_lt_of_le heFin with heq | hlt
  · rw [heq]; exact hρFin
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  -- a failure time below `e + ε'`
  set ε' := min (ε / 2) (((sFin : ℝ) - e) / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.2 hlt))
  obtain ⟨t, ht, hte⟩ := exists_lt_of_csInf_lt (s := {t | (sIn : ℝ) ≤ t ∧ t ≤ sFin ∧ ¬ ok t} ∪ {(sFin : ℝ)})
    ⟨sFin, Or.inr rfl⟩ (lt_add_of_pos_right e hε'0)
  have hε'le : ε' ≤ ((sFin : ℝ) - e) / 2 := min_le_right _ _
  rcases ht with ⟨h1, h2, h3⟩ | ht
  · have ht0 : 0 ≤ t := sIn.2.trans h1
    have htFin : t < sFin := by linarith
    by_cases htD : t.toNNReal ∈ D
    · have := hD t.toNNReal htD (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact h1)
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact h2)
        (by rw [Real.coe_toNNReal _ ht0]; exact h3)
      rw [Real.coe_toNNReal _ ht0] at this
      linarith [min_le_left (ε / 2) (((sFin : ℝ) - e) / 2)]
    · obtain ⟨q, hqD, htq, hqt, hq⟩ := hright t.toNNReal
        (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht0]; exact h1)
        (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]; exact htFin) htD
        (by rw [Real.coe_toNNReal _ ht0]; exact h3) ε' hε'0
      rw [Real.coe_toNNReal _ ht0] at hqt
      have htq' : t < q := by
        have := NNReal.coe_lt_coe.2 htq; rwa [Real.coe_toNNReal _ ht0] at this
      have := hD q hqD (NNReal.coe_le_coe.1 (by linarith)) (NNReal.coe_le_coe.1 (by linarith)) hq
      linarith [min_le_left (ε / 2) (((sFin : ℝ) - e) / 2)]
  · rw [Set.mem_singleton_iff] at ht
    linarith

end Pathwise

end QD.Persist
