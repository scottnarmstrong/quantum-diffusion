module

public import QD.Defs.M2.Localization
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 10.7, Steps 2–5 (generic): the mesh of horizons and the union bounds (proof of Lemma 10.7)

"Simultaneously for every box and all integration endpoints up to `s'` and the stopping time … For a time reached in the interval
use the next mesh point as horizon."

* `exists_horizonMesh (hδ : 0 < δ) (h : sIn ≤ sFin) : ∃ 𝒩, IsHorizonMesh δ sIn sFin 𝒩 ∧ #𝒩 ≤ (sFin - sIn)/δ + 2`
  (the points `sIn + kδ ≤ sFin` and `sFin`).
* `nextHorizon_mem_mesh (h : IsHorizonMesh δ sIn sFin 𝒩) (hs : s ≤ sFin) : nextHorizon 𝒩 s ∈ 𝒩`.
* `union_ae (s : Finset ι) (Good : ι → Ω → Prop) (h : ∀ i ∈ s, ∃ E, P E ≤ ofReal p ∧ ∀ᵐ ω, ω ∉ E → Good i ω) :
  ∃ E, P E ≤ ofReal (#s p) ∧ ∀ᵐ ω, ω ∉ E → ∀ i ∈ s, Good i ω` (the union over the mesh horizons, and over the doubling
  intervals).
* `mesh_run h𝒩 Bound Final (hrun : ∀ s' ∈ 𝒩, ∃ E, P E ≤ ofReal p ∧ ∀ᵐ ω, ω ∉ E → Bound s' ω)
  (hstep : ∀ᵐ ω, ∀ s ∈ [sIn, sFin], Bound (nextHorizon 𝒩 s) ω → Final s ω) :
  ∃ E, P E ≤ ofReal (#𝒩 p) ∧ ∀ᵐ ω, ω ∉ E → ∀ s ∈ [sIn, sFin], Final s ω` (`Bound` from `horizon_run` at each horizon,
  `hstep` = Step 5, `real_mesh`/`circ_mesh`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.M6Relative

/-- **A mesh of horizons** of spacing `δ` on `[sIn, sFin]` with at most `(sFin - sIn)/δ + 2` points. -/
lemma exists_horizonMesh {δ sIn sFin : ℝ} (hδ : 0 < δ) (h : sIn ≤ sFin) :
    ∃ 𝒩 : Finset ℝ, IsHorizonMesh δ sIn sFin 𝒩 ∧ (𝒩.card : ℝ) ≤ (sFin - sIn) / δ + 2 := by
  set N : ℕ := ⌊(sFin - sIn) / δ⌋₊ + 1 with hN
  have hq : 0 ≤ (sFin - sIn) / δ := div_nonneg (by linarith) hδ.le
  let 𝒩 : Finset ℝ := insert sFin ((Finset.range N).image fun k : ℕ => sIn + k * δ)
  refine ⟨𝒩, ⟨fun t ht => ?_, Finset.mem_insert_self _ _, fun s hs hs' => ?_⟩, ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨h, le_rfl⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    have hk' : (k : ℝ) ≤ (sFin - sIn) / δ := by
      have := Finset.mem_range.1 hk
      have h1 : k ≤ ⌊(sFin - sIn) / δ⌋₊ := by omega
      exact (Nat.cast_le.2 h1).trans (Nat.floor_le hq)
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    rw [le_div_iff₀ hδ] at hk'
    linarith
  · set k : ℕ := ⌈(s - sIn) / δ⌉₊ with hk
    have hs0 : 0 ≤ (s - sIn) / δ := div_nonneg (by linarith) hδ.le
    have h1 : (s - sIn) / δ ≤ k := Nat.le_ceil _
    have h2 : (k : ℝ) < (s - sIn) / δ + 1 := Nat.ceil_lt_add_one hs0
    refine ⟨sIn + k * δ, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, rfl⟩), ?_, ?_⟩
    · have h3 : (s - sIn) / δ + 1 ≤ (sFin - sIn) / δ := by
        rw [div_add_one hδ.ne', div_le_div_iff_of_pos_right hδ]
        linarith
      have h4 : (k : ℝ) < ⌊(sFin - sIn) / δ⌋₊ + 1 := lt_of_lt_of_le h2 (h3.trans (Nat.lt_floor_add_one _).le)
      exact_mod_cast h4
    · rw [div_le_iff₀ hδ] at h1
      linarith
    · have h5 := (lt_div_iff₀ hδ).1 (by linarith : (k : ℝ) - 1 < (s - sIn) / δ)
      linarith
  · refine (Nat.cast_le.2 (Finset.card_insert_le _ _)).trans ?_
    push_cast
    refine (add_le_add_left (Nat.cast_le.2 Finset.card_image_le) _).trans ?_
    rw [Finset.card_range, hN]
    push_cast
    linarith [Nat.floor_le hq]

/-- The next horizon of a time before the end of the mesh is a point of the mesh. -/
lemma nextHorizon_mem_mesh {δ sIn sFin : ℝ} {𝒩 : Finset ℝ} (h : IsHorizonMesh δ sIn sFin 𝒩) {s : ℝ} (hs : s ≤ sFin) :
    nextHorizon 𝒩 s ∈ 𝒩 := by
  have hne : ({t | t ∈ 𝒩 ∧ s ≤ t} : Set ℝ).Nonempty := ⟨sFin, h.2.1, hs⟩
  have hfin : ({t | t ∈ 𝒩 ∧ s ≤ t} : Set ℝ).Finite := 𝒩.finite_toSet.subset fun t ht => ht.1
  exact (hne.csInf_mem hfin).1

/-- **Union bound** over a finite family of events, each controlling a property almost surely off it. -/
lemma union_ae {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) {p : ℝ}
    (Good : ι → Ω → Prop) (h : ∀ i ∈ s, ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → Good i ω) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (s.card * p) ∧ ∀ᵐ ω ∂P, ω ∉ E → ∀ i ∈ s, Good i ω := by
  classical
  choose! E hE hG using h
  refine ⟨⋃ i ∈ s, E i, ?_, ?_⟩
  · refine (measure_biUnion_finset_le s E).trans ?_
    refine (Finset.sum_le_sum hE).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, ω ∉ E i → Good i ω := (Filter.eventually_all_finset s).2 hG
    filter_upwards [hall] with ω hω hnot i hi
    exact hω i hi fun h' => hnot (Set.mem_biUnion hi h')

/-- **The run over a mesh of horizons**: a bound at every horizon of the mesh off an event of probability `≤ p` each, and a
deterministic step (Step 5) from the next horizon of a time to the time itself, give the final bound at every time of
`[sIn, sFin]` off an event of probability `≤ #𝒩 p`. -/
lemma mesh_run {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ sIn sFin : ℝ} {𝒩 : Finset ℝ}
    (h𝒩 : IsHorizonMesh δ sIn sFin 𝒩) {p : ℝ} (Bound Final : ℝ → Ω → Prop)
    (hrun : ∀ s' ∈ 𝒩, ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → Bound s' ω)
    (hstep : ∀ᵐ ω ∂P, ∀ s, sIn ≤ s → s ≤ sFin → Bound (nextHorizon 𝒩 s) ω → Final s ω) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (𝒩.card * p) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ s, sIn ≤ s → s ≤ sFin → Final s ω := by
  obtain ⟨E, hE, hG⟩ := union_ae 𝒩 Bound hrun
  refine ⟨E, hE, ?_⟩
  filter_upwards [hG, hstep] with ω hω hs hnot s h0 h1
  exact hs s h0 h1 (hω hnot _ (nextHorizon_mem_mesh h𝒩 h1))

end QD.M6Relative
