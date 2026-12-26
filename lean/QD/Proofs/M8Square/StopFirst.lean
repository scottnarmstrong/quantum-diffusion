module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Lemma 13.10, the stop of the comparison on a stretch: the first failure of an open clause

§13.2 (the comparison stops at the first time-side where a clause of the stopping rule fails;
proof of Lemma 13.10 takes expectations at that stop, so it must be a stopping time). Abstract form: for a family of
conditions
`C u ω` on a stretch `[a, b]` which hold on a relatively open set of times along every sample (the clauses are strict
inequalities of quantities continuous along the path: `QD.Lib.ClauseSetOpen`), and such that "`C` holds on `[a, t]`" is an
event of `ℱ_t` (`measurableSet_forall_stopClauses`), the first failure `τ = inf ({b} ∪ {u ∈ [a, b] : ¬ C u})` is an
`ℱ`-stopping time with `a ≤ τ ≤ b`, `C` holds on `[a, τ)`, fails at `τ` if `τ < b`, and `t < τ ↔ C` on `[a, t]` for `t < b`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.M8Square

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The first failure of `C` on `[a, b]` (`b` if there is none). -/
noncomputable def firstFail (a b : ℝ≥0) (C : ℝ≥0 → Ω → Prop) (ω : Ω) : ℝ≥0 :=
  sInf (insert b {u | u ∈ Icc a b ∧ ¬ C u ω})

variable {a b : ℝ≥0} {C : ℝ≥0 → Ω → Prop}

lemma firstFail_le (ω : Ω) : firstFail a b C ω ≤ b :=
  csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

lemma le_firstFail (hab : a ≤ b) (ω : Ω) : a ≤ firstFail a b C ω :=
  le_csInf (insert_nonempty _ _) fun x hx => by
    rcases hx with rfl | hx
    exacts [hab, hx.1.1]

lemma holds_of_lt_firstFail {ω : Ω} {u : ℝ≥0} (hu : a ≤ u) (hlt : u < firstFail a b C ω) : C u ω := by
  by_contra h
  have hmem : u ∈ insert b {u | u ∈ Icc a b ∧ ¬ C u ω} :=
    mem_insert_of_mem _ ⟨⟨hu, hlt.le.trans (firstFail_le ω)⟩, h⟩
  exact absurd (csInf_le (OrderBot.bddBelow _) hmem) (not_le.2 hlt)

/-- **At the first failure before `b`, `C` fails** (the failure set is closed in `[a, b]`). -/
lemma not_holds_firstFail (hopen : ∀ ω, ∃ U : Set ℝ≥0, IsOpen U ∧ ∀ u ∈ Icc a b, (C u ω ↔ u ∈ U)) {ω : Ω}
    (hlt : firstFail a b C ω < b) : ¬ C (firstFail a b C ω) ω := by
  obtain ⟨U, hU, hCU⟩ := hopen ω
  set F := {u | u ∈ Icc a b ∧ ¬ C u ω} with hFdef
  have hF : F = Icc a b ∩ Uᶜ := by
    ext u
    simp only [hFdef, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    exact ⟨fun h => ⟨h.1, fun hu => h.2 ((hCU u h.1).2 hu)⟩, fun h => ⟨h.1, fun hc => h.2 ((hCU u h.1).1 hc)⟩⟩
  have hFc : IsClosed F := hF ▸ isClosed_Icc.inter hU.isClosed_compl
  have hne : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have e : firstFail a b C ω = b := by
      simp only [firstFail, ← hFdef, h, insert_empty_eq, csInf_singleton]
    exact absurd e hlt.ne
  have e : firstFail a b C ω = sInf F := by
    have h1 : firstFail a b C ω = b ⊓ sInf F := csInf_insert (OrderBot.bddBelow _) hne
    rw [h1] at hlt ⊢
    exact inf_eq_right.2 (not_le.1 (inf_lt_left.1 hlt)).le
  rw [e]
  exact (hFc.csInf_mem hne (OrderBot.bddBelow _)).2

/-- `t < τ` iff `C` holds on `[a, t]`, for `t ∈ [a, b)`. -/
lemma lt_firstFail_iff (hab : a ≤ b) (hopen : ∀ ω, ∃ U : Set ℝ≥0, IsOpen U ∧ ∀ u ∈ Icc a b, (C u ω ↔ u ∈ U))
    {ω : Ω} {t : ℝ≥0} (htb : t < b) : t < firstFail a b C ω ↔ ∀ u ∈ Icc a t, C u ω := by
  refine ⟨fun h u hu => holds_of_lt_firstFail hu.1 (hu.2.trans_lt h), fun h => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  exact not_holds_firstFail hopen (hle.trans_lt htb) (h _ ⟨le_firstFail hab ω, hle⟩)

/-- **The first failure is a stopping time.** -/
theorem isStoppingTime_firstFail {ℱ : Filtration ℝ≥0 mΩ} (hab : a ≤ b)
    (hopen : ∀ ω, ∃ U : Set ℝ≥0, IsOpen U ∧ ∀ u ∈ Icc a b, (C u ω ↔ u ∈ U))
    (hmeas : ∀ t, a ≤ t → t < b → MeasurableSet[ℱ t] {ω | ∀ u ∈ Icc a t, C u ω}) :
    IsStoppingTime ℱ fun ω => (firstFail a b C ω : WithTop ℝ≥0) := by
  intro t
  simp only [WithTop.coe_le_coe]
  by_cases hta : t < a
  · have e : {ω | firstFail a b C ω ≤ t} = ∅ :=
      eq_empty_of_forall_notMem fun ω h => absurd ((le_firstFail hab ω).trans h) (not_le.2 hta)
    rw [e]
    exact @MeasurableSet.empty _ (ℱ t)
  rw [not_lt] at hta
  by_cases hbt : b ≤ t
  · have e : {ω | firstFail a b C ω ≤ t} = univ := eq_univ_of_forall fun ω => (firstFail_le ω).trans hbt
    rw [e]
    exact @MeasurableSet.univ _ (ℱ t)
  rw [not_le] at hbt
  have e : {ω | firstFail a b C ω ≤ t} = {ω | ∀ u ∈ Icc a t, C u ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, ← lt_firstFail_iff hab hopen hbt, not_lt]
  rw [e]
  exact (hmeas t hta hbt).compl

end QD.M8Square
