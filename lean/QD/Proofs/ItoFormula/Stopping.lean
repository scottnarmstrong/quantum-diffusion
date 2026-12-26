module

public import QD.Proofs.ItoFormula.Basic
public import QD.Lib.Sampling
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Optional stopping for continuous martingales without usual conditions

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.incrMart_stoppedProcess`: a martingale with almost surely continuous paths, stopped at any stopping time,
  has increments orthogonal to the past (`QD.ItoFormula.IncrMart`), without progressivity or usual conditions. This is optional
  sampling at the stopping time `max s (min t ρ)` (`QD.Lib.Sampling.integrable_and_setIntegral_eq_of_stopping`).
* `QD.ItoFormula.aestronglyMeasurable_stoppedProcess`: the value at time `u` of a stopped adapted process with almost surely
  continuous paths is almost surely equal to a function measurable at time `u` (limit of the values at the countable-range
  stopping times `min u ⌈2ᵐ σ⌉ / 2ᵐ`, with `QD.Lib.Sampling.dyadicUp`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace QD.ItoFormula

open QD.Lib.Sampling

lemma floor_div_le (m : ℕ) (v : ℝ≥0) : (⌊v * 2 ^ m⌋₊ : ℝ≥0) / 2 ^ m ≤ v := by
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

/-- The dyadic upper approximation lies on the dyadic grid. -/
lemma dyadicUp_eq (m : ℕ) (x : ℝ≥0) : dyadicUp m x = (⌊dyadicUp m x * 2 ^ m⌋₊ : ℝ≥0) / 2 ^ m := by
  set d' : ℝ≥0 := (⌊dyadicUp m x * 2 ^ m⌋₊ : ℝ≥0) / 2 ^ m
  have h1 : x ≤ d' := (dyadicUp_le_iff m x _).1 le_rfl
  have hd' : (⌊d' * 2 ^ m⌋₊ : ℝ≥0) / 2 ^ m = d' := by
    have : d' * 2 ^ m = (⌊dyadicUp m x * 2 ^ m⌋₊ : ℝ≥0) := div_mul_cancel₀ _ (by positivity)
    rw [this, Nat.floor_natCast]
  exact le_antisymm ((dyadicUp_le_iff m x d').2 (hd'.symm ▸ h1)) (floor_div_le m _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}

/-- `min t (dyadicUp m v)` is a stopping time when `v` is one. -/
lemma isStoppingTime_min_dyadicUp {v : Ω → ℝ≥0} (hv : IsStoppingTime 𝒢 fun ω => (v ω : WithTop ℝ≥0))
    (m : ℕ) (t : ℝ≥0) : IsStoppingTime 𝒢 fun ω => ((min t (dyadicUp m (v ω)) : ℝ≥0) : WithTop ℝ≥0) := by
  have h := (isStoppingTime_const 𝒢 t).min (isStoppingTime_dyadicUp hv m)
  simpa only [WithTop.coe_min] using h

lemma countable_range_min_dyadicUp (v : Ω → ℝ≥0) (m : ℕ) (t : ℝ≥0) :
    (Set.range fun ω => min t (dyadicUp m (v ω))).Countable := by
  refine ((Set.countable_range fun k : ℕ => ((k : ℝ≥0) / 2 ^ m : ℝ≥0)).union
    (Set.countable_singleton t)).mono ?_
  rintro _ ⟨ω, rfl⟩
  rcases min_choice t (dyadicUp m (v ω)) with h | h
  · exact Or.inr (by simp only [h, Set.mem_singleton_iff])
  · refine Or.inl ⟨⌊dyadicUp m (v ω) * 2 ^ m⌋₊, ?_⟩
    simp only
    rw [h, ← dyadicUp_eq]

/-- Values of an adapted process at a countable-range stopping time bounded by `u` are measurable at time `u`. -/
lemma measurable_stoppedValue_of_countable {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝒢 X) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝒢 fun ω => (σ ω : WithTop ℝ≥0)) (hc : (Set.range σ).Countable) {u : ℝ≥0}
    (hu : ∀ ω, σ ω ≤ u) : Measurable[𝒢 u] fun ω => X (σ ω) ω := by
  intro S hS
  have : (fun ω => X (σ ω) ω) ⁻¹' S = ⋃ r ∈ Set.range σ, {ω | σ ω = r} ∩ X r ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_range,
      exists_prop]
    exact ⟨fun h => ⟨σ ω, ⟨ω, rfl⟩, rfl, h⟩, fun ⟨r, _, hr, h⟩ => hr ▸ h⟩
  rw [this]
  refine MeasurableSet.biUnion hc fun r ⟨ω₀, hr⟩ => ?_
  have hru : r ≤ u := hr ▸ hu ω₀
  refine MeasurableSet.inter ?_ (𝒢.mono hru _ ((hX r).measurable hS))
  have h1 := hσ.measurableSet_eq r
  simp only [WithTop.coe_eq_coe] at h1
  exact 𝒢.mono hru _ h1

lemma untopA_coe' (x : ℝ≥0) : (x : WithTop ℝ≥0).untopA = x := rfl

/-- An almost sure limit of functions measurable for a sub-σ-algebra is almost surely equal to a measurable one. -/
lemma aestronglyMeasurable_of_tendsto_sub {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, (@StronglyMeasurable _ _ _ (m)) (f n))
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : (@AEStronglyMeasurable _ _ _ (m)) g P := by
  have hS : MeasurableSet[m] {ω | ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c)} :=
    measurableSet_exists_tendsto fun n => (hf n).measurable
  have htr : ∀ᵐ ω ∂(P.trim hm), ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c) := by
    rw [ae_iff]
    change (P.trim hm) {ω | ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c)}ᶜ = 0
    rw [trim_measurableSet_eq hm hS.compl]
    exact mem_ae_iff.1 (by filter_upwards [lim] with ω h using ⟨_, h⟩)
  obtain ⟨fl, hfl, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (m₀ := m) (μ := P.trim hm)
    (fun n => (hf n).aestronglyMeasurable) htr
  refine ⟨fl, hfl, ?_⟩
  filter_upwards [lim, ae_of_ae_trim hm hlim] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

/-- Rewriting `max s (min t ρ)` as an `ℝ≥0`-valued function. -/
noncomputable def clampTime (s t : ℝ≥0) (ρ : WithTop ℝ≥0) : ℝ≥0 := max s (min t (ρ.untopD t))

lemma coe_clampTime (s t : ℝ≥0) (ρ : WithTop ℝ≥0) :
    (clampTime s t ρ : WithTop ℝ≥0) = max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) ρ) := by
  rcases eq_or_ne ρ ⊤ with rfl | hρ'
  · rw [clampTime, WithTop.untopD_top, min_self, min_eq_left le_top, WithTop.coe_max]
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hρ'
    rw [clampTime, WithTop.untopD_coe, WithTop.coe_max, WithTop.coe_min]

lemma isStoppingTime_clampTime {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝒢 ρ) (s t : ℝ≥0) :
    IsStoppingTime 𝒢 fun ω => (clampTime s t (ρ ω) : WithTop ℝ≥0) := by
  simp_rw [coe_clampTime]
  exact (isStoppingTime_const 𝒢 s).max ((isStoppingTime_const 𝒢 t).min hρ)

lemma stoppedProcess_sub_eq_clampTime (Z : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) : stoppedProcess Z ρ t ω - stoppedProcess Z ρ s ω = Z (clampTime s t (ρ ω)) ω - Z s ω := by
  simp only [stoppedProcess, clampTime]
  rcases eq_or_ne (ρ ω) ⊤ with h | h
  · rw [h]
    rw [min_eq_left le_top, min_eq_left le_top, untopA_coe', untopA_coe', WithTop.untopD_top,
      min_self, max_eq_right hst]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hr]
    rw [← WithTop.coe_min, ← WithTop.coe_min, untopA_coe', untopA_coe', WithTop.untopD_coe]
    rcases le_or_gt r s with hr | hr
    · rw [min_eq_right hr, min_eq_right (hr.trans hst), max_eq_left hr, sub_self, sub_self]
    · rw [min_eq_left hr.le, max_eq_right (le_min hst hr.le)]

lemma stoppedProcess_eq_clampTime (Z : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess Z ρ t ω = Z (clampTime 0 t (ρ ω)) ω := by
  simp only [stoppedProcess, clampTime]
  rcases eq_or_ne (ρ ω) ⊤ with h | h
  · rw [h]
    rw [min_eq_left le_top, untopA_coe', WithTop.untopD_top, min_self, max_eq_right zero_le]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    rw [← hr]
    rw [← WithTop.coe_min, untopA_coe', WithTop.untopD_coe, max_eq_right zero_le]

variable [IsFiniteMeasure P]

/-- **Optional stopping.** A martingale with almost surely continuous paths, stopped at any stopping time, has increments
orthogonal to the past. -/
theorem incrMart_stoppedProcess {Z : ℝ≥0 → Ω → ℝ} (hZ : Martingale Z 𝒢 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝒢 ρ) :
    IncrMart P 𝒢 (stoppedProcess Z ρ) := by
  intro s t hst
  set v : Ω → ℝ≥0 := fun ω => clampTime s t (ρ ω) with hv_def
  have hv : IsStoppingTime 𝒢 fun ω => (v ω : WithTop ℝ≥0) := isStoppingTime_clampTime hρ s t
  obtain ⟨hint, heq⟩ := integrable_and_setIntegral_eq_of_stopping hZ hc hv hst (fun ω => le_max_left _ _)
    (fun ω => max_le hst (min_le_left _ _))
  have hfun : (fun ω => stoppedProcess Z ρ t ω - stoppedProcess Z ρ s ω) = fun ω => Z (v ω) ω - Z s ω := by
    ext ω; exact stoppedProcess_sub_eq_clampTime Z ρ hst ω
  refine ⟨hfun ▸ hint.sub (hZ.integrable s), fun A hA => ?_⟩
  rw [hfun, integral_sub hint.integrableOn (hZ.integrable s).integrableOn, heq A hA, sub_self]

omit [IsFiniteMeasure P] in
/-- The stopped value at time `u` of an adapted process with almost surely continuous paths is almost surely equal to a
function measurable at time `u`. -/
theorem aestronglyMeasurable_stoppedProcess {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝒢 X)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝒢 ρ) (u : ℝ≥0) :
    (@AEStronglyMeasurable _ _ _ (𝒢 u)) (stoppedProcess X ρ u) P := by
  set v : Ω → ℝ≥0 := fun ω => clampTime 0 u (ρ ω) with hv_def
  have hv : IsStoppingTime 𝒢 fun ω => (v ω : WithTop ℝ≥0) := isStoppingTime_clampTime hρ 0 u
  have hvu (ω : Ω) : v ω ≤ u := max_le zero_le (min_le_left _ _)
  have hval (ω : Ω) : stoppedProcess X ρ u ω = X (v ω) ω := stoppedProcess_eq_clampTime X ρ u ω
  let σ (m : ℕ) (ω : Ω) : ℝ≥0 := min u (dyadicUp m (v ω))
  have hmeas (m : ℕ) : (@StronglyMeasurable _ _ _ (𝒢 u)) fun ω => X (σ m ω) ω :=
    (measurable_stoppedValue_of_countable hX (isStoppingTime_min_dyadicUp hv m u)
      (countable_range_min_dyadicUp v m u) fun ω => min_le_left _ _).stronglyMeasurable
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m => X (σ m ω) ω) atTop (𝓝 (stoppedProcess X ρ u ω)) := by
    filter_upwards [hc] with ω hω
    rw [hval]
    have := (tendsto_dyadicUp (v ω)).min (tendsto_const_nhds (x := u))
    rw [min_eq_left (hvu ω)] at this
    exact (hω.tendsto _).comp (by simpa only [σ, min_comm] using this)
  exact aestronglyMeasurable_of_tendsto_sub (𝒢.le u) hmeas hlim

end QD.ItoFormula
