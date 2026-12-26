module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Analytic sets are null measurable

Choquet's capacitability argument for a finite measure. It is used by Corollary 19.5 to integrate the failure probabilities of the
shell
bounds over the random conductance field (the paper leaves measurability implicit).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace QD.Mass

/-- A neighbourhood of the compact box `{σ | σ ≤ n}` of the Baire space contains a set of the form `{σ | ∀ i < k, σ i ≤ n i}`. -/
lemma exists_cylinder_subset (n : ℕ → ℕ) {W : Set (ℕ → ℕ)} (hW : IsOpen W) (h : {σ | ∀ i, σ i ≤ n i} ⊆ W) :
    ∃ k, {σ : ℕ → ℕ | ∀ i < k, σ i ≤ n i} ⊆ W := by
  by_contra hc
  have hc' : ∀ k, ∃ σ : ℕ → ℕ, (∀ i < k, σ i ≤ n i) ∧ σ ∉ W := fun k => by
    obtain ⟨σ, hσ, hσW⟩ := not_subset.1 fun hsub => hc ⟨k, hsub⟩
    exact ⟨σ, hσ, hσW⟩
  choose σ hσ hσW using hc'
  have hK : IsCompact {σ : ℕ → ℕ | ∀ i, σ i ≤ n i} := by
    have e : {σ : ℕ → ℕ | ∀ i, σ i ≤ n i} = univ.pi fun i => Iic (n i) := by
      ext
      simp [Pi.le_def]
    rw [e]
    exact isCompact_univ_pi fun i => (finite_Iic (n i)).isCompact
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k i => min (σ k i) (n i)) fun k i => min_le_right _ _
  have hlim' : Tendsto (fun k => σ (φ k)) atTop (𝓝 τ) := by
    refine tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 hlim i).congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    exact min_eq_left (hσ (φ k) i (hk.trans_le hφ.le_apply))
  obtain ⟨k, hk⟩ := (hlim'.eventually (hW.mem_nhds (h hτ))).exists
  exact hσW (φ k) hk

variable {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α]

/-- **Capacitability**: the outer measure of the range of a continuous map on the Baire space is approximated from inside by the
measures of compact subsets. -/
lemma exists_isCompact_subset_range (μ : Measure α) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → α} (hf : Continuous f) {ε : ENNReal}
    (hε : ε ≠ 0) : ∃ K ⊆ range f, IsCompact K ∧ μ (range f) ≤ μ K + ε := by
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  -- one more bound loses little
  have step : ∀ (k : ℕ) (n : ℕ → ℕ), ∃ m : ℕ,
      μ (f '' {σ | ∀ i < k, σ i ≤ n i}) ≤ μ (f '' {σ | (∀ i < k, σ i ≤ n i) ∧ σ k ≤ m}) + δ k := by
    intro k n
    set A : ℕ → Set α := fun m => f '' {σ | (∀ i < k, σ i ≤ n i) ∧ σ k ≤ m} with hA
    have hmono : Monotone A := fun a b hab => image_mono fun σ hσ => ⟨hσ.1, hσ.2.trans hab⟩
    have hU : f '' {σ | ∀ i < k, σ i ≤ n i} = ⋃ m, A m := by
      rw [hA, ← image_iUnion]
      congr 1
      ext σ
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨σ k, h, le_rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [hU, hmono.measure_iUnion]
    by_contra h
    push Not at h
    have h' : ∀ m, μ (A m) + δ k ≤ ⨆ m, μ (A m) := fun m => (h m).le
    have h2 : (⨆ m, μ (A m)) + δ k ≤ ⨆ m, μ (A m) := by
      rw [ENNReal.iSup_add]
      exact iSup_le h'
    have hfin : (⨆ m, μ (A m)) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top μ univ) (iSup_le fun m => measure_mono (subset_univ _))
    exact absurd h2 (not_le.2 (ENNReal.lt_add_right hfin (ENNReal.coe_ne_zero.2 (hδ0 k).ne')))
  choose next hnext using step
  -- the bounds, chosen one after the other
  let p : ℕ → ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun k q => Function.update q k (next k q)) k
  have hp : ∀ k, p (k + 1) = Function.update (p k) k (next k (p k)) := fun _ => rfl
  set n : ℕ → ℕ := fun i => next i (p i) with hn
  have hpn : ∀ k i, i < k → p k i = n i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [hp, Function.update_apply]
      split_ifs with h
      · rw [h]
      · exact ih i (by omega)
  set C : ℕ → Set (ℕ → ℕ) := fun k => {σ | ∀ i < k, σ i ≤ n i} with hC
  have hCp : ∀ k, C k = {σ | ∀ i < k, σ i ≤ p k i} := fun k => by
    ext σ
    exact forall₂_congr fun i hi => by rw [hpn k i hi]
  have hCs : ∀ k, C (k + 1) = {σ | (∀ i < k, σ i ≤ p k i) ∧ σ k ≤ next k (p k)} := fun k => by
    ext σ
    simp only [hC, mem_ofPred_eq]
    refine ⟨fun h => ⟨fun i hi => (hpn k i hi).symm ▸ h i (by omega), h k (by omega)⟩, fun h i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact hpn k i hi ▸ h.1 i hi
    · exact hi ▸ h.2
  have hind : ∀ k, μ (range f) ≤ μ (f '' C k) + ∑ i ∈ Finset.range k, (δ i : ENNReal) := by
    intro k
    induction k with
    | zero =>
      have e : C 0 = univ := eq_univ_of_forall fun σ i hi => absurd hi (Nat.not_lt_zero i)
      rw [e, image_univ, Finset.sum_range_zero, add_zero]
    | succ k ih =>
      have h := hnext k (p k)
      rw [← hCp, ← hCs] at h
      rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range k, (δ i : ENNReal)), ← add_assoc]
      exact ih.trans (by gcongr)
  set Cinf : Set (ℕ → ℕ) := {σ | ∀ i, σ i ≤ n i} with hCinf
  have hK : IsCompact Cinf := by
    have e : Cinf = univ.pi fun i => Iic (n i) := by
      ext
      simp [hCinf, Pi.le_def]
    rw [e]
    exact isCompact_univ_pi fun i => (finite_Iic (n i)).isCompact
  refine ⟨f '' Cinf, image_subset_range _ _, hK.image hf, ?_⟩
  have hanti : Antitone fun k => closure (f '' C k) := fun a b hab =>
    closure_mono (image_mono fun σ hσ i hi => hσ i (hi.trans_le hab))
  have hInter : ⋂ k, closure (f '' C k) ⊆ f '' Cinf := by
    intro y hy
    by_contra hyK
    obtain ⟨U, V, hU, hV, hKU, hyV, hUV⟩ := (hK.image hf).separation_of_notMem hyK
    obtain ⟨k, hk⟩ := exists_cylinder_subset n (hU.preimage hf) (image_subset_iff.1 hKU)
    have h1 : f '' C k ⊆ Vᶜ := image_subset_iff.2 fun σ hσ hσV => hUV.le_bot ⟨hk hσ, hσV⟩
    exact closure_minimal h1 hV.isClosed_compl (mem_iInter.1 hy k) hyV
  have hlim : μ (⋂ k, closure (f '' C k)) = ⨅ k, μ (closure (f '' C k)) :=
    hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
  have hle : μ (range f) ≤ (⨅ k, μ (closure (f '' C k))) + ε := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun k => (hind k).trans (add_le_add (measure_mono subset_closure) ?_)
    exact (ENNReal.sum_le_tsum _).trans hδ.le
  exact hle.trans (add_le_add (hlim ▸ measure_mono hInter) le_rfl)

/-- **Analytic sets are null measurable** for every finite measure. -/
lemma nullMeasurableSet_of_analyticSet (μ : Measure α) [IsFiniteMeasure μ] {s : Set α} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  have h : ∀ k : ℕ, ∃ K ⊆ range f, IsCompact K ∧ μ (range f) ≤ μ K + (k : ENNReal)⁻¹ := fun k =>
    exists_isCompact_subset_range μ hf (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  choose K hKf hK hμK using h
  set F : Set α := ⋃ k, K k with hF
  have hFm : MeasurableSet F := MeasurableSet.iUnion fun k => (hK k).isClosed.measurableSet
  have hFs : F ⊆ range f := iUnion_subset hKf
  have hle : μ (range f) ≤ μ F := by
    refine ge_of_tendsto' (x := atTop) (f := fun k : ℕ => μ F + (k : ENNReal)⁻¹) ?_ fun k => ?_
    · simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    · exact (hμK k).trans (add_le_add (measure_mono (subset_iUnion K k)) le_rfl)
  refine NullMeasurableSet.congr hFm.nullMeasurableSet (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 hFs, measure_empty]
  · set T := toMeasurable μ (range f)
    have h1 : μ (T \ F) = 0 := by
      rw [measure_sdiff (hFs.trans (subset_toMeasurable _ _)) hFm.nullMeasurableSet (measure_ne_top _ _),
        measure_toMeasurable]
      exact tsub_eq_zero_of_le hle
    exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable _ _)) h1

end QD.Mass
