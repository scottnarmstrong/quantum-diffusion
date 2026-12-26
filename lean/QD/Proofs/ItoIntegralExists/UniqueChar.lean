module

public import QD.Proofs.ItoIntegralExists.Unique

/-!
# Uniqueness of the characterized integral

Any `X` with `QD.IsItoIntegralReal P ℱ W b X` is indistinguishable from `Yint`: take normal forms of `X`, `X² - ∫ ∑ bᵢ²` and
`X Wᵢ - ∫ bᵢ` with a common localizing sequence `σ_k`, stop further at `θ_k`, and apply `eq_of_brackets` to `ρ_k = σ_k ∧ θ_k`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

theorem stop_ind_value {V Z : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hVZ : ∀ t, V t ω = Z t ω)
    (hZ0 : Z 0 ω = 0) (t : ℝ≥0) :
    stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (V i)) τ t ω = Z (min (t : WithTop ℝ≥0) (τ ω)).untopA ω := by
  by_cases hτ : ⊥ < τ ω
  · simp only [stoppedProcess, Set.indicator_of_mem (show ω ∈ {ω | ⊥ < τ ω} from hτ), hVZ]
  · have hb : τ ω = ⊥ := le_bot_iff.mp (not_lt.mp hτ)
    have e : min (t : WithTop ℝ≥0) (τ ω) = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hb, min_bot_right]
      rfl
    simp only [stoppedProcess, Set.indicator_of_notMem (show ω ∉ {ω | ⊥ < τ ω} from hτ), e, untopA_coe, hZ0]

variable [Fintype κ] {b : κ → ℝ≥0 → Ω → ℝ}

theorem integral_stopF_sq_cut {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) (τ : Ω → WithTop ℝ≥0)
    (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, ∑ i, stopF τ (trunc b) i s.toNNReal ω * stopF τ (trunc b) i s.toNNReal ω =
      ∫ s in (0 : ℝ)..((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ), ∑ i, b i s.toNNReal ω ^ 2 := by
  have hh : IntervalIntegrable (fun s : ℝ ↦ ∑ i, b i s.toNNReal ω ^ 2) volume 0 t := by
    have := IntervalIntegrable.sum (Finset.univ : Finset κ) fun i _ ↦ hg i t
    simpa only [Finset.sum_fn] using this
  refine integral_cut (τ ω) hh fun s _ _ ↦ ?_
  by_cases hc : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
  · have e : ∀ i, stopF τ (trunc b) i s.toNNReal ω = b i s.toNNReal ω := fun i ↦ by
      rw [stopF, Set.indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc),
        trunc_eq_of_good hg]
    simp only [e, hc, ↓reduceIte, sq]
  · have e : ∀ i, stopF τ (trunc b) i s.toNNReal ω = 0 := fun i ↦ by
      rw [stopF, Set.indicator_of_notMem (show ω ∉ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc)]
    simp only [e, hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem integral_stopF_cut (hb : ∀ i, IsStronglyProgressive ℱ (b i)) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) (τ : Ω → WithTop ℝ≥0)
    (i : κ) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..t, stopF τ (trunc b) i s.toNNReal ω =
      ∫ s in (0 : ℝ)..((min (t : WithTop ℝ≥0) (τ ω)).untopA : ℝ), b i s.toNNReal ω := by
  have hh : IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω) volume 0 t :=
    intervalIntegrable_of_sq (measurable_section (hb i) ω) (hg i t)
  refine integral_cut (τ ω) hh fun s _ _ ↦ ?_
  by_cases hc : ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
  · rw [stopF, Set.indicator_of_mem (show ω ∈ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc),
      trunc_eq_of_good hg]
    simp only [hc, ↓reduceIte]
  · rw [stopF, Set.indicator_of_notMem (show ω ∉ {ω' | ((s.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω'} from hc)]
    simp only [hc, ↓reduceIte]

/-- The family of processes to localize jointly. -/
noncomputable def famF (V0 V1 : ℝ≥0 → Ω → ℝ) (V2 : κ → ℝ≥0 → Ω → ℝ) : Option (Option κ) → ℝ≥0 → Ω → ℝ
  | none => V0
  | some none => V1
  | some (some i) => V2 i

/-- **Uniqueness**: any process with the characterization equals `Yint`. -/
theorem eq_Yint (hW : IsBrownianFamily P ℱ W) (hb : ∀ i, IsStronglyProgressive ℱ (b i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsItoIntegralReal P ℱ W b X) : ∀ᵐ ω ∂P, ∀ t, X t ω = Yint hW hb t ω := by
  have := bm_prob hW
  obtain ⟨-, -, hXa, hX0, hXc, hXq, hXw⟩ := hX
  have hu : IsStronglyProgressive ℱ fun s ω ↦ ∑ i, b i s ω ^ 2 := progressive_sqSum hb
  have hadp1 : StronglyAdapted ℱ fun t ω ↦ X t ω ^ 2 - QD.timeIntegral (fun s ↦ ∑ i, b i s ω ^ 2) 0 t := by
    intro t
    simp only [timeIntegral_zero_eq]
    exact ((hXa t).pow 2).sub (measurable_integral_progressive hu (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  have hadp2 : ∀ i, StronglyAdapted ℱ fun t ω ↦ X t ω * W i t ω - QD.timeIntegral (fun s ↦ b i s ω) 0 t := by
    intro i t
    simp only [timeIntegral_zero_eq]
    exact ((hXa t).mul (bm_measurable hW i t).stronglyMeasurable).sub
      (measurable_integral_progressive (hb i) (NNReal.coe_nonneg t) le_rfl).stronglyMeasurable
  obtain ⟨V0, -, hXV0, -, hV0l⟩ := isNF_of_clm hXa hXc
  obtain ⟨V1, -, hXV1, -, hV1l⟩ := isNF_of_clm hadp1 hXq
  choose V2 _ hXV2 _ hV2l using fun i ↦ isNF_of_clm (hadp2 i) (hXw i)
  obtain ⟨σ, hσ, hσg⟩ := exists_common_loc (isStable_goodMart (ℱ := ℱ) (P := P)) Finset.univ
    (X := famF V0 V1 V2) fun j _ ↦ by
      rcases j with _ | _ | i
      exacts [hV0l, hV1l, hV2l i]
  have hθ := isLocalizingSequence_theta hb hint
  have hρ : ∀ k, IsStoppingTime ℱ fun ω ↦ min (σ k ω) (theta b k ω) := fun k ↦
    (hσ.isStoppingTime k).min (hθ.isStoppingTime k)
  have hG : ∀ k j, IsGoodMart ℱ P (stoppedProcess (fun i ↦ {ω | ⊥ < min (σ k ω) (theta b k ω)}.indicator
      (famF V0 V1 V2 j i)) fun ω ↦ min (σ k ω) (theta b k ω)) := fun k j ↦ by
    rw [stop_ind_min]
    exact isStable_goodMart _ (hσg k j (Finset.mem_univ _)) _ (hθ.isStoppingTime k)
  -- each localized piece agrees with `Yint`
  have hloc : ∀ k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X (min (t : WithTop ℝ≥0) (min (σ k ω) (theta b k ω))).untopA ω =
      Yint hW hb (min (t : WithTop ℝ≥0) (min (σ k ω) (theta b k ω))).untopA ω := by
    intro k
    set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (σ k ω) (theta b k ω) with hρdef
    have hle : ∀ ω, ρ ω ≤ theta b k ω := fun ω ↦ min_le_right _ _
    have hh : IsH2 ℱ P (stopF ρ (trunc b)) ((k : ℝ≥0) + 1) := by
      rw [← stopF_gloc_of_le hle]
      exact IsH2.stop (isH2_gloc hW hb k) (hρ k)
    obtain ⟨J, hJ⟩ := exists_isH2Int hW hh
    have hvan : ∀ i (s : ℝ≥0) ω, ¬ ((s : WithTop ℝ≥0) ≤ ρ ω) → stopF ρ (trunc b) i s ω = 0 :=
      fun i s ω hc ↦ Set.indicator_of_notMem (show ω ∉ {ω' | (s : WithTop ℝ≥0) ≤ ρ ω'} from hc) _
    have hgood : ∀ᵐ ω ∂P, (∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ b i s.toNNReal ω ^ 2) volume 0 t) ∧
        X 0 ω = 0 ∧ (∀ t, X t ω = V0 t ω) ∧
        (∀ t, X t ω ^ 2 - QD.timeIntegral (fun s ↦ ∑ i, b i s ω ^ 2) 0 t = V1 t ω) ∧
        ∀ i t, X t ω * W i t ω - QD.timeIntegral (fun s ↦ b i s ω) 0 t = V2 i t ω := by
      filter_upwards [hint, hX0, hXV0, hXV1, ae_all_iff.mpr hXV2] with ω h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    have hval : ∀ᵐ ω ∂P, ∀ j t, stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (famF V0 V1 V2 j i)) ρ t ω =
        (match j with
          | none => X
          | some none => fun t ω ↦ X t ω ^ 2 - QD.timeIntegral (fun s ↦ ∑ i, b i s ω ^ 2) 0 t
          | some (some i) => fun t ω ↦ X t ω * W i t ω - QD.timeIntegral (fun s ↦ b i s ω) 0 t)
          (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω := by
      filter_upwards [hgood] with ω ⟨_, h0, h3, h4, h5⟩ j t
      rcases j with _ | _ | i
      · exact stop_ind_value (fun t ↦ (h3 t).symm) h0 t
      · exact stop_ind_value (fun t ↦ (h4 t).symm) (by simp [h0, QD.timeIntegral]) t
      · exact stop_ind_value (fun t ↦ (h5 i t).symm) (by simp [h0, QD.timeIntegral]) t
    have hcore := eq_of_brackets hW hh (hρ k) hvan hJ (hG k none).1 (hG k none).2.2
      (M := stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (famF V0 V1 V2 none i)) ρ)
      (Q := stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (famF V0 V1 V2 (some none) i)) ρ)
      (R := fun j ↦ stoppedProcess (fun i ↦ {ω | ⊥ < ρ ω}.indicator (famF V0 V1 V2 (some (some j)) i)) ρ)
      (by
        filter_upwards [hval, hX0] with ω hv h0
        rw [hv none 0]
        have e : min ((0 : ℝ≥0) : WithTop ℝ≥0) (ρ ω) = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
          min_eq_left (by simp)
        simp only [e, untopA_coe]
        exact h0)
      (hG k (some none)).1
      (fun t ↦ by
        filter_upwards [hval, hgood] with ω hv ⟨hg, _⟩
        simp only [hv none t, hv (some none) t, timeIntegral_zero_eq, integral_stopF_sq_cut hg ρ t, sq])
      (fun i ↦ (hG k (some (some i))).1)
      (fun i t ↦ by
        filter_upwards [hval, hgood] with ω hv ⟨hg, _⟩
        simp only [hv none t, hv (some (some i)) t, timeIntegral_zero_eq, integral_stopF_cut hb hg ρ i t]
        rfl)
    filter_upwards [hcore, hval, Yint_stop_gen hW hb hint (hρ k) hle hJ] with ω hc hv hy t
    exact ((hv none t).symm.trans (hc t)).trans (hy t).symm
  filter_upwards [ae_all_iff.mpr hloc, (hσ.min hθ).tendsto_top] with ω hω hlim t
  obtain ⟨k, hk⟩ := ((WithTop.tendsto_nhds_top_iff _).mp hlim t).exists
  have e : min (t : WithTop ℝ≥0) (min (σ k ω) (theta b k ω)) = t := min_eq_left hk.le
  have := hω k t
  rwa [e, untopA_coe] at this

end QD.ItoIntegralExists
