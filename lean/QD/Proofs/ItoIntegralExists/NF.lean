module

public import QD.Proofs.ItoIntegralExists.OST
public import QD.Proofs.ItoIntegralExists.Version
public import QD.Defs.M2.ItoIntegral

/-!
# Normal forms of continuous local martingales

`IsNF X`: `X` is indistinguishable from a progressive process with almost surely continuous paths that is locally a progressive
martingale with almost surely continuous paths (`IsGoodMart`, a stable property by optional stopping). An adapted continuous local
martingale has a normal form (`isNF_of_clm`), normal forms give continuous local martingales (`IsNF.clm`), and normal forms are
closed under linear combinations. `isNF_of_local`: an adapted process whose stopped processes agree almost surely with martingales
has a normal form. `exists_common_loc`: finitely many local properties have a common localizing sequence.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem coe_untopA_min (i : ℝ≥0) (x : WithTop ℝ≥0) :
    (((min (i : WithTop ℝ≥0) x).untopA : ℝ≥0) : WithTop ℝ≥0) = min (i : WithTop ℝ≥0) x := by
  cases x
  · rw [min_eq_left le_top, untopA_coe]
  · rename_i r
    rw [← WithTop.coe_min, untopA_coe]

theorem stop_ind_min (X : ℝ≥0 → Ω → ℝ) (σ ρ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun i ↦ {ω | ⊥ < min (σ ω) (ρ ω)}.indicator (X i)) (fun ω ↦ min (σ ω) (ρ ω)) =
      stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator
        (stoppedProcess (fun i ↦ {ω | ⊥ < σ ω}.indicator (X i)) σ i)) ρ := by
  ext i ω
  simp only [stoppedProcess, Set.indicator, Set.mem_ofPred_eq, lt_min_iff, coe_untopA_min]
  have e : min (min (i : WithTop ℝ≥0) (ρ ω)) (σ ω) = min (i : WithTop ℝ≥0) (min (σ ω) (ρ ω)) := by
    rw [min_assoc, min_comm (ρ ω)]
  rw [e]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- A common localizing sequence for finitely many processes satisfying a stable property locally. -/
theorem exists_common_loc {p : (ℝ≥0 → Ω → ℝ) → Prop} (hp : IsStable ℱ p) {ι : Type*} (s : Finset ι)
    {X : ι → ℝ≥0 → Ω → ℝ} (h : ∀ j ∈ s, Locally p ℱ (X j) P) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧
      ∀ n, ∀ j ∈ s, p (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X j i)) (τ n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun n j hj ↦ absurd hj (Finset.notMem_empty j)⟩
  | insert a s ha ih =>
    obtain ⟨τ, hτ, hτp⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hXa := h a (Finset.mem_insert_self a s)
    refine ⟨min τ hXa.localSeq, hτ.min hXa.isLocalizingSequence_localSeq, fun n j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have e : (min τ hXa.localSeq) n = fun ω ↦ min (hXa.localSeq n ω) (τ n ω) := by
        funext ω
        exact min_comm _ _
      rw [e, stop_ind_min]
      exact hp _ (hXa.stoppedProcess_localSeq n) _ (hτ.isStoppingTime n)
    · have e : (min τ hXa.localSeq) n = fun ω ↦ min (τ n ω) (hXa.localSeq n ω) := rfl
      rw [e, stop_ind_min]
      exact hp _ (hτp n j hj) _ (hXa.isLocalizingSequence_localSeq.isStoppingTime n)

theorem isStronglyProgressive_indicator {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive ℱ V) {S : Set Ω}
    (hS : MeasurableSet[ℱ 0] S) : IsStronglyProgressive ℱ fun t ↦ S.indicator (V t) :=
  fun t ↦ (hV t).indicator (measurable_snd (ℱ.mono bot_le _ hS))

theorem continuous_stop_ind {V : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : Continuous fun t ↦ V t ω) :
    Continuous fun t ↦ stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (V i)) τ t ω := by
  refine continuous_stoppedProcess ?_
  by_cases hω : ⊥ < τ ω
  · simpa only [Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from hω)] using h
  · simpa only [Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from hω)] using continuous_const

theorem stop_ind_congr {X Y : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ∀ t, X t ω = Y t ω) (t : ℝ≥0) :
    stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ t ω =
      stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (Y i)) τ t ω := by
  simp only [stoppedProcess, Set.indicator_apply, h]

/-- Normal form of a continuous local martingale. -/
def IsNF (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ V ∧ (∀ᵐ ω ∂P, ∀ t, X t ω = V t ω) ∧
    (∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) ∧ Locally (IsGoodMart ℱ P) ℱ V P

theorem IsNF.clm {X : ℝ≥0 → Ω → ℝ} (h : IsNF ℱ P X) : IsContLocalMartingale P ℱ X := by
  obtain ⟨V, -, hXV, hc, hloc⟩ := h
  refine ⟨?_, V, hXV, hloc.mono fun _ h ↦ h.1⟩
  filter_upwards [hXV, hc] with ω h1 h2
  rwa [show (fun t ↦ X t ω) = fun t ↦ V t ω from funext h1]

theorem clm_congr {X X' : ℝ≥0 → Ω → ℝ} (h : IsContLocalMartingale P ℱ X) (hXX' : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    IsContLocalMartingale P ℱ X' := by
  obtain ⟨hc, Y, hXY, hY⟩ := h
  refine ⟨?_, Y, ?_, hY⟩
  · filter_upwards [hc, hXX'] with ω h1 h2
    rwa [show (fun t ↦ X' t ω) = fun t ↦ X t ω from funext fun t ↦ (h2 t).symm]
  · filter_upwards [hXY, hXX'] with ω h1 h2 t
    rw [← h2 t, h1 t]

/-- An adapted process with continuous paths whose stopped processes are almost surely martingales has a normal form. -/
theorem isNF_of_local [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence ℱ τ P)
    {M : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, Martingale (M n) ℱ P)
    (heq : ∀ n, ∀ᵐ ω ∂P, ∀ t, stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) t ω = M n t ω) :
    IsNF ℱ P X := by
  obtain ⟨V, hV, hXV⟩ := exists_progressive_version hX hc
  have hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω := by
    filter_upwards [hXV, hc] with ω h1 h2
    rwa [show (fun t ↦ V t ω) = fun t ↦ X t ω from funext fun t ↦ (h1 t).symm]
  refine ⟨V, hV, hXV, hVc, τ, hτ, fun n ↦ ?_⟩
  have hprog : IsStronglyProgressive ℱ (stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (V i)) (τ n)) :=
    (isStronglyProgressive_indicator hV (measurableSet_bot_lt (hτ.isStoppingTime n))).stoppedProcess
      (hτ.isStoppingTime n)
  refine ⟨martingale_congr_ae (hM n) hprog.stronglyAdapted fun t ↦ ?_, hprog, ?_⟩
  · filter_upwards [hXV, heq n] with ω h1 h2
    rw [← h2 t]
    exact stop_ind_congr (fun s ↦ (h1 s).symm) t
  · filter_upwards [hVc] with ω h using continuous_stop_ind h

theorem isNF_of_clm [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (h : IsContLocalMartingale P ℱ X) : IsNF ℱ P X := by
  obtain ⟨hc, Y, hXY, τ, hτ, hY⟩ := h
  refine isNF_of_local hX hc hτ hY fun n ↦ ?_
  filter_upwards [hXY] with ω h t
  exact stop_ind_congr h t

end QD.ItoIntegralExists
