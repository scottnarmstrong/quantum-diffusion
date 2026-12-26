module

public import QD.Proofs.Propagation.Frame
public import QD.Lib.BranchMeasurable
public import QD.Lib.ItoWindow

/-!
# Proposition 11.1, Step 2: progressive versions of the branch on a window

Source: ("The stop gives the hypotheses of Lemma 7.12") and (the branch along
the path up to the stop). The canonical branch `branchOf` is defined by a choice, so the resolvent `resOf` is not known to be
progressive. On a window `[s_a, τ]` (`τ` a stopping time) along which the branch exists and is continuous, the windowed process
`1_{s_a ≤ t ≤ τ} f_t` is progressive:

* `measurable_branch_on`, `measurable_resOf_on`: at a fixed time, on a measurable set `A` of paths at which a branch exists, the
  branch and its resolvent are measurable (uniqueness of the branch, Proposition 5.1, through
  `QD.Lib.BranchMeasurable.measurable_branch`, applied to the input patched off `A`);
* `progressive_window`: a process adapted on the window and continuous on `[s_a, τ(ω)]` for every `ω`, cut off outside the
  window, is progressive (the progressive cut `QD.Lib.ItoWindow.isStronglyProgressive_cut`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Matrix

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The branch at a fixed time on a measurable set -/

section Branch

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **The branch is measurable on a measurable set of states at which it exists.** -/
lemma measurable_branch_on (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) {z : ℂ} {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable Hs)
    (hb : ∀ ω ∈ A, (Hs ω).IsHermitian ∧ ∃ g, M4.IsStabilityBranch (Hs ω) (walkMatrix c Λ) s z g) :
    Measurable fun ω => if ω ∈ A then branchOf (walkMatrix c Λ) (Hs ω) s z else 0 := by
  classical
  rcases A.eq_empty_or_nonempty with hA0 | ⟨ω₀, hω₀⟩
  · have e : (fun ω => if ω ∈ A then branchOf (walkMatrix c Λ) (Hs ω) s z else 0) = fun _ => 0 :=
      funext fun ω => ite_eq_right (by rw [hA0]; exact Set.notMem_empty ω)
    rw [e]
    exact measurable_const
  set H' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => if ω ∈ A then Hs ω else Hs ω₀
  have hH' : Measurable H' := Measurable.ite hA hHm measurable_const
  have hA' : ∀ ω, (H' ω).IsHermitian ∧ ∃ g, M4.IsStabilityBranch (H' ω) (walkMatrix c Λ) s z g := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [H', hω, ite_true]
      exact hb ω hω
    · simp only [H', hω, ite_false]
      exact hb ω₀ hω₀
  have hg := QD.Lib.BranchMeasurable.measurable_branch hstab hc0 hc1 hbox hc hdeg hM hs hH' (fun ω => (hA' ω).1)
    (fun ω => branchOf_spec (hA' ω).2)
  have e : (fun ω => if ω ∈ A then branchOf (walkMatrix c Λ) (Hs ω) s z else 0) =
      fun ω => if ω ∈ A then branchOf (walkMatrix c Λ) (H' ω) s z else 0 :=
    funext fun ω => by by_cases hω : ω ∈ A <;> simp only [H', hω, ite_true, ite_false]
  rw [e]
  exact Measurable.ite hA hg measurable_const

/-- **The resolvent of the branch is measurable on a measurable set of states at which the branch exists.** -/
lemma measurable_resOf_on (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) {z : ℂ} {A : Set Ω} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHm : Measurable Hs)
    (hb : ∀ ω ∈ A, (Hs ω).IsHermitian ∧ ∃ g, M4.IsStabilityBranch (Hs ω) (walkMatrix c Λ) s z g) :
    Measurable fun ω => if ω ∈ A then resOf (walkMatrix c Λ) (Hs ω) s z else 0 := by
  have hg := measurable_branch_on hstab hc0 hc1 hbox hc hdeg hM hs hA hHm hb
  have hR := QD.Lib.BranchMeasurable.measurable_shiftedResolvent (S := walkMatrix c Λ) (s := s) (z := z) hHm hg
  have e : (fun ω => if ω ∈ A then resOf (walkMatrix c Λ) (Hs ω) s z else 0) =
      fun ω => if ω ∈ A then shiftedResolvent (Hs ω) (walkMatrix c Λ) s z
        (if ω ∈ A then branchOf (walkMatrix c Λ) (Hs ω) s z else 0) else 0 :=
    funext fun ω => by by_cases hω : ω ∈ A <;> simp only [hω, ite_true, ite_false, resOf]
  rw [e]
  exact Measurable.ite hA hR measurable_const

end Branch

/-! ### Windowed processes -/

section Window

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A process adapted on a window and continuous on it, cut off outside the window, is progressive.** The progressive cut
`QD.Lib.ItoWindow.isStronglyProgressive_cut` of the process cut off after `τ`. -/
theorem progressive_window {sa : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    {f : ℝ≥0 → Ω → E} (hf : ∀ u, sa ≤ u → Measurable[ℱ u] fun ω => if u ≤ τ ω then f u ω else 0)
    (hc : ∀ ω, ContinuousOn (fun t => f t ω) (Set.Icc sa (τ ω))) :
    IsStronglyProgressive ℱ fun t ω => if sa ≤ t ∧ t ≤ τ ω then f t ω else 0 := by
  have e : (fun t ω => if sa ≤ t ∧ t ≤ τ ω then f t ω else 0) =
      fun t ω => if sa ≤ t ∧ t ≤ τ ω then (if t ≤ τ ω then f t ω else 0) else 0 := by
    funext t ω
    by_cases ht : sa ≤ t ∧ t ≤ τ ω
    · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht.2]
    · rw [ite_eq_right ht, ite_eq_right ht]
  rw [e]
  exact QD.Lib.ItoWindow.isStronglyProgressive_cut hτ hf fun ω => (hc ω).congr fun t ht => ite_eq_left ht.2

end Window

end QD.Propagation
