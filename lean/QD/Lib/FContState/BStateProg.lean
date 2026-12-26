module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.SpecificLimits.Basic
public import QD.Lib.ItoTools

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: progressivity of processes continuous up to a stop

§11.2, proof of Proposition 11.5. The state `(v, 𝒴)` and its coefficients are functions of the input and of the selected
trace fields, which are adapted and continuous only up to the stop `σ` (`stronglyAdapted_clampSel`, `continuousOn_clampSel`).
Such a process, stopped at `σ` and set to zero before `s_in`, is progressive (`progressive_stopped`): its value at
`t ∧ σ` is the limit of its values at the dyadic times below (`measurable_stoppedValue`), and a process continuous in time and
measurable in `ω` is jointly measurable. Hence every measurable function of time and of the process, cut to the live times
`(s_in, σ]` or `[s_in, σ]`, is progressive (`progressive_cut`, `progressive_cut'`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace QD.Lib.FContState

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- The minimum of a fixed time and a stopping time is measurable at the fixed time. -/
lemma measurable_min_stop {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω => min t (σ ω)) := by
  let : MeasurableSpace Ω := ℱ t
  refine measurable_of_Iic fun x => ?_
  by_cases hx : t ≤ x
  · have e : (fun ω => min t (σ ω)) ⁻¹' Iic x = univ := eq_univ_of_forall fun ω => (min_le_left _ _).trans hx
    rw [e]
    exact MeasurableSet.univ
  · push Not at hx
    have e : (fun ω => min t (σ ω)) ⁻¹' Iic x = {ω | ((σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ x} := by
      ext ω
      simp only [mem_preimage, mem_Iic, min_le_iff, mem_ofPred_eq, WithTop.coe_le_coe]
      exact ⟨fun h => h.resolve_left (not_le.2 hx), Or.inr⟩
    rw [e]
    exact ℱ.mono hx.le _ (hσ x)

/-- The dyadic lower approximation of order `k` of a time `t ≥ s_in`, on the grid `s_in + 2^{-k}ℕ`. -/
noncomputable def dyadicFrom (sIn : ℝ≥0) (k : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  sIn + (⌊((t : ℝ) - sIn) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k

lemma coe_dyadicFrom (sIn : ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    (dyadicFrom sIn k t : ℝ) = sIn + (⌊((t : ℝ) - sIn) * 2 ^ k⌋₊ : ℝ) / 2 ^ k := by
  simp [dyadicFrom]

lemma le_dyadicFrom (sIn : ℝ≥0) (k : ℕ) (t : ℝ≥0) : sIn ≤ dyadicFrom sIn k t := le_self_add

lemma dyadicFrom_le {sIn t : ℝ≥0} (h : sIn ≤ t) (k : ℕ) : dyadicFrom sIn k t ≤ t := by
  rw [← NNReal.coe_le_coe, coe_dyadicFrom]
  have h0 : 0 ≤ ((t : ℝ) - sIn) * 2 ^ k := mul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h)) (by positivity)
  have h1 : (⌊((t : ℝ) - sIn) * 2 ^ k⌋₊ : ℝ) / 2 ^ k ≤ (t : ℝ) - sIn := by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le h0
  linarith

lemma tendsto_dyadicFrom {sIn t : ℝ≥0} (h : sIn ≤ t) : Tendsto (fun k => dyadicFrom sIn k t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  simp_rw [coe_dyadicFrom]
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (sub_nonneg.2 (NNReal.coe_le_coe.2 h))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  have h2 := (tendsto_const_nhds (x := (sIn : ℝ))).add h1
  rw [add_sub_cancel] at h2
  exact h2

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {F : ℝ≥0 → Ω → E} {σ : Ω → ℝ≥0} {sIn : ℝ≥0}

omit [SecondCountableTopology E] in
/-- **The value at `t ∧ σ`** of an adapted process continuous on `[s_in, σ]` is measurable at `t`. -/
theorem measurable_stoppedValue (hF : StronglyAdapted ℱ F)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (hin : ∀ ω, sIn ≤ σ ω)
    (hc : ∀ ω, ContinuousOn (fun t => F t ω) (Icc sIn (σ ω))) {t : ℝ≥0} (ht : sIn ≤ t) :
    Measurable[ℱ t] (fun ω => F (min t (σ ω)) ω) := by
  let : MeasurableSpace Ω := ℱ t
  have hτ : Measurable fun ω => min t (σ ω) := measurable_min_stop hσ t
  -- the grid values
  let G : ℕ → ℕ → Ω → E := fun k j => F (min t (sIn + (j : ℝ≥0) / 2 ^ k))
  have hG : ∀ k j, Measurable (G k j) := fun k j =>
    ((hF _).measurable.mono (ℱ.mono (min_le_left _ _)) le_rfl : Measurable[ℱ t] _)
  let N : ℕ → Ω → ℕ := fun k ω => ⌊(((min t (σ ω) : ℝ≥0) : ℝ) - sIn) * 2 ^ k⌋₊
  have hN : ∀ k, Measurable (N k) := fun k =>
    Nat.measurable_floor.comp ((hτ.coe_nnreal_real.sub_const _).mul_const _)
  have happ : ∀ k ω, G k (N k ω) ω = F (dyadicFrom sIn k (min t (σ ω))) ω := by
    intro k ω
    have hle : dyadicFrom sIn k (min t (σ ω)) ≤ t :=
      (dyadicFrom_le (le_min ht (hin ω)) k).trans (min_le_left _ _)
    simp only [G, N]
    rw [min_eq_right (by simpa [dyadicFrom] using hle)]
    rfl
  have hmeas : ∀ k, Measurable fun ω => F (dyadicFrom sIn k (min t (σ ω))) ω := by
    intro k
    have h2 : Measurable fun p : Ω × ℕ => G k p.2 p.1 := measurable_from_prod_countable_left fun j => hG k j
    have h3 := h2.comp (measurable_id.prodMk (hN k))
    have e : (fun ω => F (dyadicFrom sIn k (min t (σ ω))) ω) = (fun p : Ω × ℕ => G k p.2 p.1) ∘ fun ω => (ω, N k ω) :=
      funext fun ω => (happ k ω).symm
    rw [e]
    exact h3
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun ω => ?_)
  have hmem : min t (σ ω) ∈ Icc sIn (σ ω) := ⟨le_min ht (hin ω), min_le_right _ _⟩
  have hlim : Tendsto (fun k => dyadicFrom sIn k (min t (σ ω))) atTop (𝓝[Icc sIn (σ ω)] (min t (σ ω))) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyadicFrom (le_min ht (hin ω)), Eventually.of_forall fun k =>
      ⟨le_dyadicFrom _ _ _, (dyadicFrom_le (le_min ht (hin ω)) k).trans (min_le_right _ _)⟩⟩
  exact (hc ω _ hmem).tendsto.comp hlim

/-- **The stopped process** of an adapted process continuous on `[s_in, σ]`, set to zero before `s_in`, is progressive. -/
theorem progressive_stopped (hF : StronglyAdapted ℱ F)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (hin : ∀ ω, sIn ≤ σ ω)
    (hc : ∀ ω, ContinuousOn (fun t => F t ω) (Icc sIn (σ ω))) :
    IsStronglyProgressive ℱ (fun t ω => if sIn ≤ t then F (min t (σ ω)) ω else 0) := by
  intro i
  by_cases hi : sIn ≤ i
  · let u : Set.Iic i → Ω → E := fun s ω => F (min (max (s : ℝ≥0) sIn) (σ ω)) ω
    have hu_cont : ∀ ω, Continuous fun s => u s ω := by
      intro ω
      refine (hc ω).comp_continuous ((continuous_subtype_val.max continuous_const).min continuous_const) fun s => ?_
      exact ⟨le_min (le_max_right _ _) (hin ω), min_le_right _ _⟩
    have hu_meas : ∀ s, @StronglyMeasurable _ _ _ (ℱ i) (u s) := by
      intro s
      have hs : max (s : ℝ≥0) sIn ≤ i := max_le s.2 hi
      exact ((measurable_stoppedValue hF hσ hin hc (le_max_right (s : ℝ≥0) sIn)).mono (ℱ.mono hs) le_rfl).stronglyMeasurable
    let : MeasurableSpace Ω := ℱ i
    have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hu_cont hu_meas
    have hset : MeasurableSet {p : Set.Iic i × Ω | sIn ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    refine (congrArg StronglyMeasurable (funext fun p => ?_)).mp (h.indicator hset)
    by_cases hp : sIn ≤ (p.1 : ℝ≥0)
    · simp only [Set.indicator, mem_ofPred_eq, hp, ite_true, Function.uncurry, u, max_eq_left hp]
    · simp only [Set.indicator, mem_ofPred_eq, hp, ite_false]
  · convert (stronglyMeasurable_const : @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (ℱ i))
      fun _ : Set.Iic i × Ω => (0 : E)) using 1
    funext p
    exact ite_eq_right_iff.2 fun h => absurd (h.trans p.1.2) hi

variable {E' : Type*} [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']

/-- A measurable function of time and of the stopped process is progressive. -/
lemma progressive_comp_stopped (hF : StronglyAdapted ℱ F)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (hin : ∀ ω, sIn ≤ σ ω)
    (hc : ∀ ω, ContinuousOn (fun t => F t ω) (Icc sIn (σ ω))) {Ψ : ℝ≥0 → E → E'} (hΨ : Measurable (Function.uncurry Ψ)) :
    IsStronglyProgressive ℱ (fun t ω => Ψ t (if sIn ≤ t then F (min t (σ ω)) ω else 0)) := by
  intro i
  let : MeasurableSpace Ω := ℱ i
  have h1 : Measurable fun p : Set.Iic i × Ω => (if sIn ≤ (p.1 : ℝ≥0) then F (min (p.1 : ℝ≥0) (σ p.2)) p.2 else 0) :=
    (progressive_stopped hF hσ hin hc i).measurable
  exact (hΨ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk h1)).stronglyMeasurable

/-- **A measurable function of time and of the process, cut to `(s_in, σ]`, is progressive.** -/
theorem progressive_cut (hF : StronglyAdapted ℱ F)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω : ℝ≥0) : WithTop ℝ≥0))) (hin : ∀ ω, sIn ≤ σ ω)
    (hc : ∀ ω, ContinuousOn (fun t => F t ω) (Icc sIn (σ ω))) {Ψ : ℝ≥0 → E → E'} (hΨ : Measurable (Function.uncurry Ψ)) :
    IsStronglyProgressive ℱ (fun t ω => if sIn < t ∧ t ≤ σ ω then Ψ t (F t ω) else 0) := by
  intro i
  let : MeasurableSpace Ω := ℱ i
  have h1 := progressive_comp_stopped hF hσ hin hc hΨ i
  have hset : MeasurableSet {p : Set.Iic i × Ω | sIn < (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2} :=
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (QD.Lib.ItoTools.measurableSet_le_stoppingTime hσ i)
  refine (congrArg StronglyMeasurable (funext fun p => ?_)).mp (h1.indicator hset)
  by_cases hp : sIn < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ σ p.2
  · have hp' : sIn < (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2 := ⟨hp.1, WithTop.coe_le_coe.2 hp.2⟩
    simp only [Set.indicator, mem_ofPred_eq, hp', hp, and_self, ite_true, hp.1.le, min_eq_left hp.2]
  · have hp' : ¬ (sIn < (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2) := fun h =>
      hp ⟨h.1, WithTop.coe_le_coe.1 h.2⟩
    simp only [Set.indicator, mem_ofPred_eq, hp', hp, ite_false]

end QD.Lib.FContState
