module

public import QD.Proofs.ItoFormula.Localize
public import QD.Proofs.ItoFormula.Measurability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Paths clamped to a random time interval, compact sublevel sets and the exit processes

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.tset s₀ ρ`: the times between `s₀` and `ρ`; a function continuous there stays continuous after clamping the time
  to `[s₀, ρ']`, `ρ' ≤ ρ` (`QD.ItoFormula.continuous_comp_clampTime`).
* `QD.ItoFormula.Kset U n`: the compact set of points of norm at most `n` and at distance at least `1/(n+1)` from `Uᶜ`; it lies
  in `U` when `U` is open.
* `QD.ItoFormula.Vproc`: the norm of the clamped process and the inverse distance of the clamped process to `Uᶜ`; they are
  measurable at time `u` and have continuous paths when the process is continuous and in `U` on `[s₀, τ]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal

namespace QD.ItoFormula

section Clamp

/-- The times between `s₀` and `ρ`. -/
def tset (s₀ : ℝ≥0) (ρ : WithTop ℝ≥0) : Set ℝ≥0 := {v | s₀ ≤ v ∧ (v : WithTop ℝ≥0) ≤ ρ}

lemma tset_mono {s₀ : ℝ≥0} {ρ ρ' : WithTop ℝ≥0} (h : ρ' ≤ ρ) : tset s₀ ρ' ⊆ tset s₀ ρ :=
  fun _ hv => ⟨hv.1, hv.2.trans h⟩

lemma clampTime_eq_self {s₀ u : ℝ≥0} {ρ : WithTop ℝ≥0} (h1 : s₀ ≤ u) (h2 : (u : WithTop ℝ≥0) ≤ ρ) :
    clampTime s₀ u ρ = u := by
  have := coe_clampTime s₀ u ρ
  rw [min_eq_left h2, max_eq_right (WithTop.coe_le_coe.2 h1)] at this
  exact WithTop.coe_injective this

lemma clampTime_mem {s₀ : ℝ≥0} {ρ : WithTop ℝ≥0} (h : (s₀ : WithTop ℝ≥0) ≤ ρ) (u : ℝ≥0) :
    clampTime s₀ u ρ ∈ tset s₀ ρ := by
  refine ⟨le_max_left _ _, ?_⟩
  rw [coe_clampTime]
  exact max_le h (min_le_right _ _)

lemma clampTime_of_lt {s₀ : ℝ≥0} {ρ : WithTop ℝ≥0} (h : ρ < s₀) (u : ℝ≥0) : clampTime s₀ u ρ = s₀ := by
  have hc := coe_clampTime s₀ u ρ
  rw [max_eq_left ((min_le_right _ _).trans h.le)] at hc
  exact WithTop.coe_injective hc

lemma clampTime_le {s₀ u : ℝ≥0} (h : s₀ ≤ u) (ρ : WithTop ℝ≥0) : clampTime s₀ u ρ ≤ u := by
  have hc := coe_clampTime s₀ u ρ
  have : (clampTime s₀ u ρ : WithTop ℝ≥0) ≤ u := by
    rw [hc]
    exact max_le (WithTop.coe_le_coe.2 h) (min_le_left _ _)
  exact WithTop.coe_le_coe.1 this

lemma continuous_clampTime (s₀ : ℝ≥0) (ρ : WithTop ℝ≥0) : Continuous fun u => clampTime s₀ u ρ := by
  rcases eq_or_ne ρ ⊤ with rfl | hρ'
  · simp only [clampTime, WithTop.untopD_top, min_self]
    exact continuous_const.max continuous_id
  · obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hρ'
    simp only [clampTime, WithTop.untopD_coe]
    exact continuous_const.max (continuous_id.min continuous_const)

lemma continuous_comp_clampTime {α : Type*} [TopologicalSpace α] {f : ℝ≥0 → α} {s₀ : ℝ≥0} {ρ ρ' : WithTop ℝ≥0}
    (hf : ContinuousOn f (tset s₀ ρ)) (hρ : ρ' ≤ ρ) : Continuous fun u => f (clampTime s₀ u ρ') := by
  by_cases h : (s₀ : WithTop ℝ≥0) ≤ ρ'
  · exact hf.comp_continuous (continuous_clampTime s₀ ρ') fun u => tset_mono hρ (clampTime_mem h u)
  · push Not at h
    simp only [clampTime_of_lt h]
    exact continuous_const

/-- A path given by an Itô decomposition is continuous where the decomposition holds. -/
lemma continuousOn_of_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x Nf Df : ℝ≥0 → E} {s₀ : ℝ≥0}
    {ρ : WithTop ℝ≥0} (hN : Continuous Nf)
    (hD : ∀ T : ℝ≥0, IntervalIntegrable (fun s : ℝ => Df s.toNNReal) volume s₀ T)
    (hrep : ∀ u ∈ tset s₀ ρ, x u = x s₀ + (Nf u - Nf s₀) + ∫ s in (s₀ : ℝ)..u, Df s.toNNReal) :
    ContinuousOn x (tset s₀ ρ) := by
  have hc : Continuous fun u : ℝ≥0 => x s₀ + (Nf u - Nf s₀) + ∫ s in (s₀ : ℝ)..u, Df s.toNNReal :=
    (continuous_const.add (hN.sub continuous_const)).add (continuous_primitive hD)
  exact hc.continuousOn.congr hrep

end Clamp

section Kset

variable {E : Type*} [NormedAddCommGroup E]

/-- Points of norm at most `n` at distance at least `1/(n+1)` from `Uᶜ`. -/
def Kset (U : Set E) (n : ℕ) : Set E :=
  {x | ‖x‖ ≤ n ∧ (Uᶜ.Nonempty → 1 / ((n : ℝ) + 1) ≤ infDist x Uᶜ)}

lemma isCompact_Kset [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E) (n : ℕ) : IsCompact (Kset U n) := by
  refine (isCompact_closedBall (0 : E) n).of_isClosed_subset ?_ fun x hx => mem_closedBall_zero_iff.2 hx.1
  by_cases hne : Uᶜ.Nonempty
  · have e : Kset U n = closedBall 0 n ∩ {x | 1 / ((n : ℝ) + 1) ≤ infDist x Uᶜ} := by
      ext x
      simp only [Kset, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun h => ⟨h.1, h.2 hne⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    rw [e]
    exact isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt Uᶜ))
  · have e : Kset U n = closedBall 0 n := by
      ext x
      simp only [Kset, mem_ofPred_eq, mem_closedBall_zero_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hne⟩⟩
    rw [e]
    exact isClosed_closedBall

lemma Kset_subset (U : Set E) (n : ℕ) : Kset U n ⊆ U := by
  intro x hx
  by_contra hxU
  have h1 := hx.2 ⟨x, hxU⟩
  rw [infDist_zero_of_mem (show x ∈ Uᶜ from hxU)] at h1
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma mem_Kset {U : Set E} (hU : IsOpen U) {n : ℕ} {x : E} (hx : x ∈ U) (h1 : ‖x‖ ≤ n)
    (h2 : (infDist x Uᶜ)⁻¹ ≤ n) : x ∈ Kset U n := by
  refine ⟨h1, fun hne => ?_⟩
  have hpos : 0 < infDist x Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx
  have h3 : infDist x Uᶜ * (infDist x Uᶜ)⁻¹ ≤ infDist x Uᶜ * n := mul_le_mul_of_nonneg_left h2 hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at h3
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Kset

section Vproc

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*} [NormedAddCommGroup E]

/-- The two exit processes: the norm and the inverse distance to `Uᶜ` of the process clamped to `[s₀, τ]`. -/
noncomputable def Vproc (U : Set E) (X : ℝ≥0 → Ω → E) (s₀ : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (e : Bool) (u : ℝ≥0)
    (ω : Ω) : ℝ :=
  if e then ‖X (clampTime s₀ u (τ ω)) ω‖ else (infDist (X (clampTime s₀ u (τ ω)) ω) Uᶜ)⁻¹

lemma measurable_Vproc {ℱ : Filtration ℝ≥0 mΩ} {U : Set E} {X : ℝ≥0 → Ω → E} (hX : IsStronglyProgressive ℱ X)
    {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (e : Bool) {u : ℝ≥0} (hu : s₀ ≤ u) :
    Measurable[ℱ u] (Vproc U X s₀ τ e u) := by
  have hsv : (@StronglyMeasurable _ _ _ (ℱ u)) fun ω => X (clampTime s₀ u (τ ω)) ω := by
    have h := stronglyMeasurable_stoppedValue_of_le hX (isStoppingTime_clampTime hτ s₀ u)
      (n := u) fun ω => WithTop.coe_le_coe.2 (clampTime_le hu _)
    exact h
  cases e with
  | true => exact (continuous_norm.comp_stronglyMeasurable hsv).measurable
  | false => exact ((continuous_infDist_pt Uᶜ).comp_stronglyMeasurable hsv).measurable.inv

lemma continuous_Vproc {U : Set E} {X : ℝ≥0 → Ω → E} {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hc : ContinuousOn (fun v => X v ω) (tset s₀ (τ ω))) (hU : ∀ v ∈ tset s₀ (τ ω), X v ω ∈ U) (hUo : IsOpen U)
    (e : Bool) : Continuous fun u => Vproc U X s₀ τ e u ω := by
  have hcl := continuous_comp_clampTime hc (le_refl (τ ω))
  cases e with
  | true => exact continuous_norm.comp hcl
  | false =>
    simp only [Vproc, Bool.false_eq_true, ite_false]
    by_cases h : (s₀ : WithTop ℝ≥0) ≤ τ ω
    · by_cases hne : Uᶜ.Nonempty
      · refine ((continuous_infDist_pt Uᶜ).comp hcl).inv₀ fun u => ?_
        exact ((hUo.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h' => h' (hU _ (clampTime_mem h u))).ne'
      · rw [not_nonempty_iff_eq_empty] at hne
        simp only [hne, infDist_empty, inv_zero]
        exact continuous_const
    · push Not at h
      simp only [clampTime_of_lt h]
      exact continuous_const

lemma mem_Kset_of_Vproc {U : Set E} (hU : IsOpen U) {X : ℝ≥0 → Ω → E} {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    {n : ℕ} {u : ℝ≥0} (hu : u ∈ tset s₀ (τ ω)) (hXU : X u ω ∈ U) (hV : ∀ e, Vproc U X s₀ τ e u ω ≤ n) :
    X u ω ∈ Kset U n := by
  have h1 := hV true
  have h2 := hV false
  simp only [Vproc, clampTime_eq_self hu.1 hu.2, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  exact mem_Kset hU hXU h1 h2

end Vproc

end QD.ItoFormula
