module

public import QD.Lib.RegularStop

/-!
# `QD.Lib.M8Stretch`: the patched exit stop on one stretch

§13.2 (the stop of §13: "the first time ... at which one of the following bounds reaches its threshold
or is violated") on one stretch `[s_a, s_b]` between consecutive correction times, by the following route For a family `W` adapted
to `ℱ₂ = (ℱᴺ)₊` with continuous paths for every `ω`, a start input `H₀` and a frozen matrix `D`
known at `s_a`, a measurable null set `N` and a closed set `F` of states `(t, H, D)`:

* the bad set `K = N ∪ {(s_a, H₀, D) ∉ F}` is known at `s_a` for `ℱ₂`;
* the input `H` is the start `H₀` patched on `K` by its value at a fixed path `ω_p ∉ K`, continued by the Brownian formula, and the
  frozen matrix is patched likewise;
* the stop `τ` is `s_a` on `K`, and the exit time `exitNN` of the state `(t, H_t, D)` from `F` (capped at `s_b`) elsewhere.

`exists_patchedStop`: `τ` is an `ℱ₂`-stopping time in `[s_a, s_b]`, the state is in `F` at every time of `[s_a, τ]` for every `ω`,
and off `N` the data are the unpatched ones and `τ ≥ s` for every `s ∈ [s_a, s_b]` up to which the unpatched state stays in `F`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace QD.Lib.M8Stretch

open QD.Lib.RegularStop

variable {Ω : Type} {n : Type}

/-- The state `(t, H_t, D)` from `s_a` on, `0` before (so that it is adapted at every time). -/
noncomputable def stopState (sa : ℝ≥0) (H : ℝ≥0 → Ω → Matrix n n ℂ) (D : Ω → Matrix n n ℂ) (t : ℝ≥0) (ω : Ω) :
    ℝ × (n → n → ℂ) × (n → n → ℂ) :=
  if sa ≤ t then ((t : ℝ), H t ω, D ω) else 0

lemma stopState_of_le {sa t : ℝ≥0} (H : ℝ≥0 → Ω → Matrix n n ℂ) (D : Ω → Matrix n n ℂ) (ω : Ω) (h : sa ≤ t) :
    stopState sa H D t ω = ((t : ℝ), (H t ω : n → n → ℂ), (D ω : n → n → ℂ)) := by
  simp only [stopState, h, ↓reduceIte]
  rfl

/-- A path continuous from the left at `t > s_a`, in a closed set at every time of `[s_a, t)`, is in it at `t`. -/
lemma mem_of_left {E : Type} [TopologicalSpace E] {f : ℝ≥0 → E} {F : Set E} (hF : IsClosed F) {sa t : ℝ≥0}
    (hst : sa < t) (hf : ContinuousWithinAt f (Ici sa) t) (h : ∀ u, sa ≤ u → u < t → f u ∈ F) : f t ∈ F := by
  have hcl : t ∈ closure (Ico sa t) := by
    rw [closure_Ico hst.ne]
    exact right_mem_Icc.2 hst.le
  have hc : ContinuousWithinAt f (Ico sa t) t := hf.mono Ico_subset_Ici_self
  exact closure_minimal (fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hx
    exact h u hu.1 hu.2) hF (hc.mem_closure_image hcl)

variable {ι : Type} [Fintype ι]

/-- The unpatched input `H₀ + ∑ᵢ (Wᵢ(t) - Wᵢ(s_a)) Vᵢ`. -/
noncomputable def freeInput (H₀ : Ω → Matrix n n ℂ) (sa : ℝ≥0) (W : ι → ℝ≥0 → Ω → ℝ) (V : ι → Matrix n n ℂ) (t : ℝ≥0)
    (ω : Ω) : Matrix n n ℂ :=
  H₀ ω + ∑ i, ((W i t ω - W i sa ω : ℝ) : ℂ) • V i

lemma freeInput_start (H₀ : Ω → Matrix n n ℂ) (sa : ℝ≥0) (W : ι → ℝ≥0 → Ω → ℝ) (V : ι → Matrix n n ℂ) (ω : Ω) :
    freeInput H₀ sa W V sa ω = H₀ ω := by
  simp [freeInput]

variable {mΩ : MeasurableSpace Ω} [Fintype n]

/-- **The patched exit stop on one stretch.** See the module docstring. -/
theorem exists_patchedStop (hex : QD.ExitStopping.Stmt) {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i t, Measurable[filt₂ P ℱ t] (W i t)) (hWc : ∀ ω i, Continuous fun t => W i t ω)
    (V : ι → Matrix n n ℂ) {sa sb : ℝ≥0} (hab : sa ≤ sb) {H₀ D : Ω → Matrix n n ℂ}
    (hH₀ : Measurable[filt₂ P ℱ sa] H₀) (hD : Measurable[filt₂ P ℱ sa] D) {N : Set Ω} (hN : MeasurableSet N)
    (hN0 : P N = 0) {F : Set (ℝ × (n → n → ℂ) × (n → n → ℂ))} (hF : IsClosed F) {ωp : Ω} (hpN : ωp ∉ N)
    (hpF : ((sa : ℝ), (H₀ ωp : n → n → ℂ), (D ωp : n → n → ℂ)) ∈ F) :
    ∃ (H : ℝ≥0 → Ω → Matrix n n ℂ) (D' : Ω → Matrix n n ℂ) (τ : Ω → ℝ≥0),
      IsStoppingTime (filt₂ P ℱ) (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) ∧
      (∀ t, sa ≤ t → Measurable[filt₂ P ℱ t] (H t)) ∧ Measurable[filt₂ P ℱ sa] D' ∧
      (∀ ω, Continuous fun t => H t ω) ∧
      (∀ t ω, H t ω = H sa ω + ∑ i, ((W i t ω - W i sa ω : ℝ) : ℂ) • V i) ∧
      (∀ ω, (H sa ω = H₀ ω ∧ D' ω = D ω) ∨ (H sa ω = H₀ ωp ∧ D' ω = D ωp)) ∧
      (∀ ω t, sa ≤ t → t ≤ τ ω → ((t : ℝ), (H t ω : n → n → ℂ), (D' ω : n → n → ℂ)) ∈ F) ∧
      (∀ ω, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb →
        (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freeInput H₀ sa W V t ω : n → n → ℂ), (D ω : n → n → ℂ)) ∈ F) →
        s ≤ τ ω ∧ D' ω = D ω ∧ ∀ t, H t ω = freeInput H₀ sa W V t ω) := by
  classical
  set ℱ₂ := filt₂ P ℱ with hℱ₂
  let K : Set Ω := N ∪ {ω | ((sa : ℝ), (H₀ ω : n → n → ℂ), (D ω : n → n → ℂ)) ∉ F}
  have hK : MeasurableSet[ℱ₂ sa] K := by
    refine (measurableSet_filt₂_of_null ℱ hN hN0 sa).union ?_
    have hm : Measurable[ℱ₂ sa] fun ω => ((sa : ℝ), (H₀ ω : n → n → ℂ), (D ω : n → n → ℂ)) :=
      measurable_const.prodMk (hH₀.prodMk hD)
    exact hm hF.measurableSet.compl
  have hpK : ωp ∉ K := by
    simp only [K, mem_union, mem_ofPred_eq, not_or, not_not]
    exact ⟨hpN, hpF⟩
  let H := patchInput K ωp H₀ sa W V
  let D' := patchStart K ωp D
  let X := stopState sa H D'
  have hHm : ∀ t, sa ≤ t → Measurable[ℱ₂ t] (H t) := fun t ht => measurable_patchInput K ωp H₀ sa W V hK hH₀ hW ht
  have hD'm : Measurable[ℱ₂ sa] D' := measurable_patchStart K ωp D hK hD
  have hHc : ∀ ω, Continuous fun t => H t ω := fun ω => continuous_patchInput K ωp H₀ sa W V (hWc ω)
  have hXm : ∀ t, Measurable[ℱ₂ t] (X t) := fun t => by
    unfold X stopState
    split_ifs with h
    · exact measurable_const.prodMk ((hHm t h).prodMk (hD'm.mono (ℱ₂.mono h) le_rfl))
    · exact measurable_const
  have hXc : ∀ ω, ContinuousOn (fun t => X t ω) (Ici sa) := fun ω => by
    have hc : Continuous fun t : ℝ≥0 => (((t : ℝ), (H t ω : n → n → ℂ), (D' ω : n → n → ℂ)) :
        ℝ × (n → n → ℂ) × (n → n → ℂ)) := NNReal.continuous_coe.prodMk ((hHc ω).prodMk continuous_const)
    exact hc.continuousOn.congr fun t ht => stopState_of_le H D' ω ht
  have hXr : ∀ ω (t : ℝ≥0), sa ≤ t → t < sb → ContinuousWithinAt (fun u => X u ω) (Ici t) t := fun ω t ht _ =>
    ((hXc ω) t ht).mono (Ici_subset_Ici.2 ht)
  let e := exitNN sa sb X F
  have he : IsStoppingTime ℱ₂ (fun ω => (e ω : WithTop ℝ≥0)) := isStoppingTime_exitNN hex hab X hXm hXr hF
  let τ : Ω → ℝ≥0 := fun ω => if ω ∈ K then sa else e ω
  have hτ : IsStoppingTime ℱ₂ (fun ω => (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_patch hK he fun ω => (exitNN_mem X F ω hab).1
  -- off `K` the data are the unpatched ones
  have hoff : ∀ ω, ω ∉ K → D' ω = D ω ∧ ∀ t, H t ω = freeInput H₀ sa W V t ω := fun ω hω =>
    ⟨by simp only [D', patchStart, hω, ↓reduceIte], fun t => patchInput_of_notMem K ωp H₀ sa W V hω t⟩
  have hon : ∀ ω, ω ∈ K → H sa ω = H₀ ωp ∧ D' ω = D ωp := fun ω hω => by
    refine ⟨?_, by simp only [D', patchStart, hω, ↓reduceIte]⟩
    simp only [H]
    rw [patchInput_start]
    simp only [patchStart, hω, ↓reduceIte]
  have hXsa : ∀ ω, X sa ω ∈ F := fun ω => by
    change stopState sa H D' sa ω ∈ F
    rw [stopState_of_le H D' ω le_rfl]
    by_cases hω : ω ∈ K
    · rw [(hon ω hω).1, (hon ω hω).2]
      exact hpF
    · rw [(hoff ω hω).1, (hoff ω hω).2, freeInput_start]
      simp only [K, mem_union, mem_ofPred_eq, not_or, not_not] at hω
      exact hω.2
  refine ⟨H, D', τ, hτ, fun ω => ?_, hHm, hD'm, hHc, fun t ω => patchInput_eq K ωp H₀ sa W V t ω, fun ω => ?_,
    fun ω t hst htτ => ?_, fun ω hωN s hs hsb hfree => ?_⟩
  · simp only [τ]
    split_ifs
    · exact ⟨le_rfl, hab⟩
    · exact exitNN_mem X F ω hab
  · by_cases hω : ω ∈ K
    · exact Or.inr (hon ω hω)
    · refine Or.inl ⟨?_, (hoff ω hω).1⟩
      rw [(hoff ω hω).2, freeInput_start]
  · rw [← stopState_of_le H D' ω hst]
    by_cases hω : ω ∈ K
    · have ht : t = sa := le_antisymm (by simpa only [τ, hω, ↓reduceIte] using htτ) hst
      rw [ht]
      exact hXsa ω
    · have hte : t ≤ e ω := by simpa only [τ, hω, ↓reduceIte] using htτ
      rcases hst.lt_or_eq with hlt | heq
      · rcases hte.lt_or_eq with hlt' | heq'
        · exact mem_of_lt_exitNN hab hst hlt'
        · exact mem_of_left hF hlt ((hXc ω) t hst) fun u hu hut =>
            mem_of_lt_exitNN hab hu (hut.trans_eq heq')
      · rw [← heq]
        exact hXsa ω
  · have hω : ω ∉ K := by
      simp only [K, mem_union, mem_ofPred_eq, not_or, not_not]
      refine ⟨hωN, ?_⟩
      have h := hfree sa le_rfl hs
      rwa [freeInput_start] at h
    obtain ⟨hD', hH⟩ := hoff ω hω
    refine ⟨?_, hD', hH⟩
    have hge : s ≤ e ω := le_exitNN hab hsb fun t hst hts => by
      simp only [X]
      rw [stopState_of_le H D' ω hst, hD', hH]
      exact hfree t hst hts
    simpa only [τ, hω, ↓reduceIte] using hge

end QD.Lib.M8Stretch
