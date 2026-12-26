module

public import QD.Lib.RegularStop
public import QD.Lib.M8Stretch.StopProc

/-!
# Proposition 11.5: the stop on one doubling interval

Source: ("`σ ≤ s_ex` be a common stop") and (Step 1 applies Proposition 7.1 on the doubling
interval `[s_a, s_b]`). The pathwise hypotheses of Proposition 7.1 are met by the following route:

* the input is continued from its value at `s_J` by the regularized family `W` (continuous paths for every `ω`, adapted to
  `ℱ₂ = (ℱᴺ)₊`), `contInput`;
* the process (time, input, start input) from `s_a` on, `stopState`, and its exit from a closed set `F`, capped at `s_b`;
* the bad set `K = N ∪ {σ < s_a} ∪ {X_{s_a} ∉ F}`, known at `s_a` for `ℱ₂`; on `K` the stop is `s_a` and the data are those of a
  fixed path `ω_p ∉ K`, elsewhere the stop is `σ ∧ exit`.

The stop is an `ℱ₂`-stopping time in `[s_a, s_b]`, the process is in `F` at every time up to it for every `ω`, and off the null
set `N` it is `σ ∧ s_b` wherever the unpatched process stays in `F` up to `σ ∧ s_b` (`exists_stop`).
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace QD.FContinuation

open QD.Lib.RegularStop QD.Lib.M8Stretch

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {ι n : Type} [Fintype ι]

/-- The input continued from `H₀` at `s_J` along `W` by the Brownian formula. -/
def contInput (H₀ : Ω → Matrix n n ℂ) (sJ : ℝ≥0) (W : ι → ℝ≥0 → Ω → ℝ) (V : ι → Matrix n n ℂ) (t : ℝ≥0) (ω : Ω) :
    Matrix n n ℂ :=
  H₀ ω + ∑ i, ((W i t ω - W i sJ ω : ℝ) : ℂ) • V i

lemma contInput_eq (H₀ : Ω → Matrix n n ℂ) (sJ : ℝ≥0) (W : ι → ℝ≥0 → Ω → ℝ) (V : ι → Matrix n n ℂ) (sa t : ℝ≥0)
    (ω : Ω) : contInput H₀ sJ W V t ω = contInput H₀ sJ W V sa ω + ∑ i, ((W i t ω - W i sa ω : ℝ) : ℂ) • V i := by
  unfold contInput
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  push_cast
  ring

lemma measurable_contInput {m : MeasurableSpace Ω} {H₀ : Ω → Matrix n n ℂ} {sJ : ℝ≥0} {W : ι → ℝ≥0 → Ω → ℝ}
    (V : ι → Matrix n n ℂ) {t : ℝ≥0} (hH₀ : Measurable[m] H₀) (hWt : ∀ i, Measurable[m] (W i t))
    (hWs : ∀ i, Measurable[m] (W i sJ)) : Measurable[m] (contInput H₀ sJ W V t) := by
  refine @Measurable.of_eval_matrix n n ℂ _ Ω m _ fun a b => ?_
  have e : (fun ω => contInput H₀ sJ W V t ω a b) =
      fun ω => H₀ ω a b + ∑ i, ((W i t ω - W i sJ ω : ℝ) : ℂ) * V i a b := funext fun ω => by
    simp only [contInput, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  refine (@Measurable.eval_matrix n n ℂ _ Ω m a b _ hH₀).add (Finset.measurable_sum _ fun i _ => ?_)
  exact (Complex.measurable_ofReal.comp ((hWt i).sub (hWs i))).mul_const _

lemma measurable_triple {m : MeasurableSpace Ω} {sa t : ℝ≥0} {H : ℝ≥0 → Ω → Matrix n n ℂ} {H₀ : Ω → Matrix n n ℂ}
    (hH : sa ≤ t → Measurable[m] (H t)) (hH₀ : sa ≤ t → Measurable[m] H₀) : Measurable[m] (stopState sa H H₀ t) := by
  unfold stopState
  split_ifs with h
  · exact measurable_const.prodMk ((hH h).prodMk (hH₀ h))
  · exact measurable_const

lemma continuousOn_triple {sa : ℝ≥0} {H : ℝ≥0 → Ω → Matrix n n ℂ} (H₀ : Ω → Matrix n n ℂ) {ω : Ω}
    (hH : Continuous fun t => H t ω) : ContinuousOn (fun t => stopState sa H H₀ t ω) (Ici sa) := by
  have hc : Continuous fun t : ℝ≥0 => (((t : ℝ), H t ω, H₀ ω) : ℝ × (n → n → ℂ) × (n → n → ℂ)) :=
    NNReal.continuous_coe.prodMk (hH.prodMk continuous_const)
  exact hc.continuousOn.congr fun t ht => stopState_of_le H H₀ ω ht

/-- A path continuous from the left at `t`, in a closed set on `[a, t)` with `a < t`, is in it at `t`. -/
lemma mem_of_forall_lt {E : Type} [TopologicalSpace E] {f : ℝ≥0 → E} {F : Set E} (hF : IsClosed F) {a t : ℝ≥0}
    (hat : a < t) (hf : ContinuousWithinAt f (Ico a t) t) (h : ∀ u, a ≤ u → u < t → f u ∈ F) : f t ∈ F := by
  have hmem : t ∈ closure (Ico a t) := by
    rw [closure_Ico hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have h1 := hf.mem_closure hmem (fun u hu => h u hu.1 hu.2)
  rwa [hF.closure_eq] at h1

/-- **The stop on one doubling interval.** `W` is a family adapted to `ℱ₂` with continuous paths for every `ω`, `H₀` the start
input known at `s_J`, `σ` an `ℱ₂`-stopping time, `N` a measurable null set and `F` closed; `ω_p` is a path off the bad set.
There are an input `H̃` (the Brownian formula from `s_a` for every `ω`, adapted from `s_a` on, continuous), a start input `H̃₀`
known at `s_a`, and an `ℱ₂`-stopping time `τ ∈ [s_a, s_b]`, with (time, `H̃`, `H̃₀`) in `F` up to `τ` for every `ω`; off `N`, where
`σ ≥ s_a` and the unpatched process stays in `F` up to `σ ∧ s_b`, `τ = σ ∧ s_b` and the data are the unpatched ones. -/
theorem exists_stop [Fintype n] (hex : QD.ExitStopping.Stmt) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i t, Measurable[filt₂ P ℱ t] (W i t)) (hWc : ∀ ω i, Continuous fun t => W i t ω) (V : ι → Matrix n n ℂ)
    {sJ sa sb : ℝ≥0} (hJa : sJ ≤ sa) (hab : sa ≤ sb) {H₀ : Ω → Matrix n n ℂ} (hH₀ : Measurable[filt₂ P ℱ sJ] H₀)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (filt₂ P ℱ) (fun ω => (σ ω : WithTop ℝ≥0))) {N : Set Ω} (hN : MeasurableSet N)
    (hN0 : P N = 0) {F : Set (ℝ × (n → n → ℂ) × (n → n → ℂ))} (hF : IsClosed F) {ωp : Ω} (hpN : ωp ∉ N)
    (hpσ : sa ≤ σ ωp) (hpF : ((sa : ℝ), (contInput H₀ sJ W V sa ωp : n → n → ℂ), (H₀ ωp : n → n → ℂ)) ∈ F) :
    ∃ (Ht : ℝ≥0 → Ω → Matrix n n ℂ) (Ht₀ : Ω → Matrix n n ℂ) (τ : Ω → ℝ≥0),
      IsStoppingTime (filt₂ P ℱ) (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) ∧
      (∀ t, sa ≤ t → Measurable[filt₂ P ℱ t] (Ht t)) ∧ Measurable[filt₂ P ℱ sa] Ht₀ ∧
      (∀ ω, Continuous fun t => Ht t ω) ∧
      (∀ t ω, Ht t ω = Ht sa ω + ∑ i, ((W i t ω - W i sa ω : ℝ) : ℂ) • V i) ∧
      (∀ ω t, sa ≤ t → t ≤ τ ω → ((t : ℝ), (Ht t ω : n → n → ℂ), (Ht₀ ω : n → n → ℂ)) ∈ F) ∧
      (∀ ω, ω ∉ N → sa ≤ σ ω →
        (∀ t, sa ≤ t → t ≤ min (σ ω) sb → ((t : ℝ), (contInput H₀ sJ W V t ω : n → n → ℂ), (H₀ ω : n → n → ℂ)) ∈ F) →
        τ ω = min (σ ω) sb ∧ Ht₀ ω = H₀ ω ∧ ∀ t, Ht t ω = contInput H₀ sJ W V t ω) := by
  classical
  set ℱ₂ := filt₂ P ℱ with hℱ₂
  have hH₀a : Measurable[ℱ₂ sa] H₀ := hH₀.mono (ℱ₂.mono hJa) le_rfl
  have hHa : Measurable[ℱ₂ sa] (contInput H₀ sJ W V sa) :=
    measurable_contInput V hH₀a (fun i => hW i sa) fun i => (hW i sJ).mono (ℱ₂.mono hJa) le_rfl
  let Y := stopState sa (contInput H₀ sJ W V) H₀
  let K : Set Ω := N ∪ {ω | σ ω < sa} ∪ {ω | Y sa ω ∉ F}
  have hK : MeasurableSet[ℱ₂ sa] K := by
    refine ((measurableSet_filt₂_of_null ℱ hN hN0 sa).union ?_).union ?_
    · have h := hσ.measurableSet_lt sa
      simpa only [WithTop.coe_lt_coe] using h
    · exact (measurable_triple (fun _ => hHa) fun _ => hH₀a) hF.measurableSet.compl
  have hpK : ωp ∉ K := by
    simp only [K, mem_union, mem_ofPred_eq, not_or, not_lt, not_not]
    exact ⟨⟨hpN, hpσ⟩, by simp only [Y]; rw [stopState_of_le _ _ _ le_rfl]; exact hpF⟩
  let Ht := patchInput K ωp (contInput H₀ sJ W V sa) sa W V
  let Ht₀ := patchStart K ωp H₀
  let X := stopState sa Ht Ht₀
  have hHtm : ∀ t, sa ≤ t → Measurable[ℱ₂ t] (Ht t) := fun t ht =>
    measurable_patchInput K ωp _ sa W V hK hHa hW ht
  have hHt₀m : Measurable[ℱ₂ sa] Ht₀ := measurable_patchStart K ωp H₀ hK hH₀a
  have hHtc : ∀ ω, Continuous fun t => Ht t ω := fun ω => continuous_patchInput K ωp _ sa W V (hWc ω)
  have hXm : ∀ t, Measurable[ℱ₂ t] (X t) := fun t =>
    measurable_triple (hHtm t) fun ht => hHt₀m.mono (ℱ₂.mono ht) le_rfl
  have hXc : ∀ ω, ContinuousOn (fun t => X t ω) (Ici sa) := fun ω => continuousOn_triple Ht₀ (hHtc ω)
  have hXr : ∀ ω (t : ℝ≥0), sa ≤ t → t < sb → ContinuousWithinAt (fun u => X u ω) (Ici t) t := fun ω t ht _ =>
    ((hXc ω) t ht).mono (Ici_subset_Ici.2 ht)
  let e := exitNN sa sb X F
  have he : IsStoppingTime ℱ₂ (fun ω => (e ω : WithTop ℝ≥0)) := isStoppingTime_exitNN hex hab X hXm hXr hF
  have hmax : IsStoppingTime ℱ₂ (fun ω => ((max (σ ω) sa : ℝ≥0) : WithTop ℝ≥0)) := by
    have h := hσ.max_const sa
    simpa only [WithTop.coe_max] using h
  let τ : Ω → ℝ≥0 := fun ω => if ω ∈ K then sa else min (max (σ ω) sa) (e ω)
  -- off `K` the patched data are the unpatched ones
  have hoff : ∀ ω, ω ∉ K → Ht₀ ω = H₀ ω ∧ ∀ t, Ht t ω = contInput H₀ sJ W V t ω := fun ω hω =>
    ⟨by simp only [Ht₀, patchStart, hω, ↓reduceIte], fun t => by
      simp only [Ht]
      rw [patchInput_of_notMem K ωp _ sa W V hω, ← contInput_eq]⟩
  have hXY : ∀ ω, ω ∉ K → ∀ t, X t ω = Y t ω := fun ω hω t => by
    simp only [X, Y, stopState, (hoff ω hω).1, (hoff ω hω).2]
  refine ⟨Ht, Ht₀, τ, isStoppingTime_patch hK (isStoppingTime_min hmax he) fun ω =>
    le_min (le_max_right _ _) (exitNN_mem X F ω hab).1, fun ω => ?_, hHtm, hHt₀m, hHtc,
    fun t ω => patchInput_eq K ωp _ sa W V t ω, fun ω t hst htτ => ?_, fun ω hωN hσω hY => ?_⟩
  · simp only [τ]
    split_ifs
    · exact ⟨le_rfl, hab⟩
    · exact ⟨le_min (le_max_right _ _) (exitNN_mem X F ω hab).1, (min_le_right _ _).trans (exitNN_mem X F ω hab).2⟩
  · rw [← stopState_of_le Ht Ht₀ ω hst]
    by_cases hω : ω ∈ K
    · have ht : t = sa := le_antisymm (by simpa only [τ, hω, ↓reduceIte] using htτ) hst
      subst ht
      have e1 : Ht t ω = contInput H₀ sJ W V t ωp := by
        simp only [Ht]
        rw [patchInput_start]
        simp only [patchStart, hω, ↓reduceIte]
      have e2 : Ht₀ ω = H₀ ωp := by simp only [Ht₀, patchStart, hω, ↓reduceIte]
      rw [stopState_of_le _ _ _ le_rfl, e1, e2]
      exact hpF
    · have hte : t ≤ e ω := htτ.trans (by simp only [τ, hω, ↓reduceIte]; exact min_le_right _ _)
      have hsa : X sa ω ∈ F := by
        rw [hXY ω hω]
        simp only [K, mem_union, mem_ofPred_eq, not_or, not_not] at hω
        exact hω.2
      rcases hte.lt_or_eq with hlt | heq
      · exact mem_of_lt_exitNN hab hst hlt
      · rcases hst.lt_or_eq with hlt' | heq'
        · refine mem_of_forall_lt hF hlt' (((hXc ω) t hst).mono Ico_subset_Ici_self) fun u hu hut => ?_
          exact mem_of_lt_exitNN hab hu (hut.trans_eq heq)
        · rw [← heq']
          exact hsa
  · have hYsa : Y sa ω ∈ F := by
      simp only [Y]
      rw [stopState_of_le _ _ _ le_rfl]
      exact hY sa le_rfl (le_min hσω hab)
    have hω : ω ∉ K := by
      simp only [K, mem_union, mem_ofPred_eq, not_or, not_lt, not_not]
      exact ⟨⟨hωN, hσω⟩, hYsa⟩
    have hge : min (σ ω) sb ≤ e ω := le_exitNN hab (min_le_right _ _) fun t hst hts => by
      rw [hXY ω hω]
      simp only [Y]
      rw [stopState_of_le _ _ _ hst]
      exact hY t hst hts
    refine ⟨?_, (hoff ω hω).1, (hoff ω hω).2⟩
    simp only [τ, hω, ↓reduceIte, max_eq_left hσω]
    exact le_antisymm (min_le_min_left _ (exitNN_mem X F ω hab).2) (le_min (min_le_left _ _) hge)

end QD.FContinuation
